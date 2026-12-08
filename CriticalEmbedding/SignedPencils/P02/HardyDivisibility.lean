import CriticalEmbedding.SignedPencils.P02.HardySignSymbolEquivariance
import CriticalEmbedding.SignedPencils.P02.HardyKoszulFaceIndex
import CriticalEmbedding.SignedPencils.P02.EquivariantIndexSquare

/-!
# Divisibility of the annihilator of the sign line on the odd sphere quotient

The two routes around the actual Hardy–Koszul square have compact difference.
Taking index characters multiplies the Koszul character by the source or
target fiber character and the Toeplitz character by the corresponding
face character. The two face counts together count every vertex of the
Boolean cube. The source fiber contains N negative coordinates. Their
character difference gives the factor −2N.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe v w

private def faceCharacter (ι : Type*) (c : ℂ) : Module.End ℂ (ι → ℂ) :=
  c • LinearMap.id

section AmplifiedScalar

universe uH uI uV

variable {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {I : Type uI} {V : Type uV} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

private theorem scalarCharacter_entry (c : ℂ) (i j : I) :
    faceCharacter I c (Pi.single j 1) i = if i = j then c else 0 := by
  by_cases h : i = j
  · subst j
    simp [faceCharacter]
  · simp [faceCharacter,Pi.single_apply,h,Ne.symm h]

private theorem scalarCharacter_action (c : ℂ) (T : H →L[ℂ] H)
    (x : HilbertCopies H I) (i : I) :
    finiteAmplificationAction (faceCharacter I c) T x i = c • T (x i) := by
  classical
  let A : Matrix I I (H →L[ℂ] H) := fun a b => faceCharacter I c (Pi.single b 1) a • T
  calc
    _ = ∑ j, A i j (x j) := matrixAmplification_apply A x i
    _ = A i i (x i) := by
      apply Finset.sum_eq_single
      · intro j _ hj
        change faceCharacter I c (Pi.single j 1) i • T (x j) = 0
        rw [scalarCharacter_entry,if_neg (Ne.symm hj),zero_smul]
      · simp
    _ = _ := by
      change faceCharacter I c (Pi.single i 1) i • T (x i) = _
      rw [scalarCharacter_entry,if_pos rfl]

private theorem transpose_scalar_matrix (c : ℂ) (S : Matrix V V ℂ) (T : H →L[ℂ] H)
    (x : HilbertCopies (HilbertCopies H V) I) :
    finiteCopiesTranspose
      (finiteAmplificationAction (faceCharacter I c) (matrixAmplification (fun v w => S v w • T)) x) =
    finiteAmplificationAction S.mulVecLin (c • copiesOperator (ι := I) T) (finiteCopiesTranspose x) := by
  let A : Matrix V V (H →L[ℂ] H) := fun v w => S v w • T
  let J : HilbertCopies H I →L[ℂ] HilbertCopies H I := c • copiesOperator T
  let B : Matrix V V (HilbertCopies H I →L[ℂ] HilbertCopies H I) :=
    fun a b => S.mulVecLin (Pi.single b 1) a • J
  have entry (v w : V) : S.mulVecLin (Pi.single w 1) v = S v w := by
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col_apply]
  apply (WithLp.ext_iff 2).mpr
  funext v
  apply (WithLp.ext_iff 2).mpr
  funext i
  change (finiteAmplificationAction (faceCharacter I c) (matrixAmplification A) x i) v =
    (matrixAmplification B (finiteCopiesTranspose x) v) i
  rw [scalarCharacter_action]
  change c • (matrixAmplification A (x i) v) = _
  rw [matrixAmplification_apply,Finset.smul_sum]
  let read := PiLp.proj (𝕜 := ℂ) 2 (fun _ : I => H) i
  change _ = read (matrixAmplification B (finiteCopiesTranspose x) v)
  rw [matrixAmplification_apply,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  change c • (S v w • T (x i w)) = S.mulVecLin (Pi.single w 1) v • (c • T (x i w))
  rw [entry]
  exact smul_comm _ _ _

end AmplifiedScalar

section FaceAction

variable {m : ℕ} {V : Type v} [Fintype V] [DecidableEq V]

private abbrev faceAction (c : ℂ) (S : Matrix V V ℂ) :=
  finiteAmplificationAction (faceCharacter (HardyParityFace m c) c) (hardyMatrixSignAction m S)

private theorem faceAction_apply (c : ℂ) (S : Matrix V V ℂ)
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m c)) (i : HardyParityFace m c) :
    faceAction c S x i = c • hardyMatrixSignAction m S (x i) :=
  scalarCharacter_action c (hardyMatrixSignAction m S) x i

private theorem faceAction_involution (c : ℂ) (hc : c*c = 1)
    (S : Matrix V V ℂ) (hS : S*S = 1)
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m c)) :
    faceAction c S (faceAction c S x) = x := by
  apply finiteAmplificationAction_involution _ _ _ (hardyMatrixSignAction_involution m S hS) x
  intro q
  change c • (c • q) = q
  rw [smul_smul,hc,one_smul]

private theorem transpose_faceAction (c : ℂ) (S : Matrix V V ℂ)
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m c)) :
    finiteCopiesTranspose (faceAction c S x) =
      finiteAmplificationAction S.mulVecLin (hardyPhysicalSectorAction m c) (finiteCopiesTranspose x) :=
  transpose_scalar_matrix c S (hardyAntipodal m) x

private abbrev vectorKoszul (hm : 0 < m) :
    HilbertCopies (HardyVectorSpace m V) (HardyParityFace m 1) →L[ℂ]
      HilbertCopies (HardyVectorSpace m V) (HardyParityFace m (-1)) :=
  hardyKoszulVectorFaceMap hm (fun i : HardyParityFace m (-1) => i.val)
    (fun i : HardyParityFace m 1 => i.val)

private theorem vectorKoszul_transpose (hm : 0 < m)
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m 1)) :
    finiteCopiesTranspose (vectorKoszul hm x) =
      copiesOperator (hardyPhysicalPlus hm) (finiteCopiesTranspose x) :=
  hardyKoszulVectorFaceMap_transpose hm _ _ x

private theorem vectorKoszul_intertwines (hm : 0 < m) (S : Matrix V V ℂ)
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m 1)) :
    vectorKoszul hm (faceAction 1 S x) = faceAction (-1) S (vectorKoszul hm x) := by
  let K := copiesOperator (ι := V) (hardyPhysicalPlus hm)
  let A := finiteAmplificationAction S.mulVecLin (hardyPhysicalSectorAction m 1)
  let B := finiteAmplificationAction S.mulVecLin (hardyPhysicalSectorAction m (-1))
  let f : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m (-1)) ≃L[ℂ]
      HilbertCopies (HardyVectorSpace m (HardyParityFace m (-1))) V := finiteCopiesTransposeEquiv
  apply f.injective
  change finiteCopiesTranspose (vectorKoszul hm (faceAction 1 S x)) =
    finiteCopiesTranspose (faceAction (-1) S (vectorKoszul hm x))
  calc
    _ = K (finiteCopiesTranspose (faceAction 1 S x)) := vectorKoszul_transpose hm _
    _ = K (A (finiteCopiesTranspose x)) := congrArg (fun y => K y) (transpose_faceAction 1 S x)
    _ = B (K (finiteCopiesTranspose x)) := finiteAmplificationAction_intertwines
      (hardyPhysicalPlus hm) (hardyPhysicalSectorAction m 1) (hardyPhysicalSectorAction m (-1))
      (hardyPhysicalPlus_intertwines hm) S.mulVecLin (finiteCopiesTranspose x)
    _ = B (finiteCopiesTranspose (vectorKoszul hm x)) :=
      congrArg (fun y => B y) (vectorKoszul_transpose hm x).symm
    _ = _ := (transpose_faceAction (-1) S (vectorKoszul hm x)).symm

private theorem vectorKoszul_fredholm (hm : 0 < m) :
    (vectorKoszul (V := V) hm).IsFredholm := by
  let e : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m 1) ≃L[ℂ]
    HilbertCopies (HardyVectorSpace m (HardyParityFace m 1)) V := finiteCopiesTransposeEquiv
  let f : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m (-1)) ≃L[ℂ]
    HilbertCopies (HardyVectorSpace m (HardyParityFace m (-1))) V := finiteCopiesTransposeEquiv
  let K := copiesOperator (ι := V) (hardyPhysicalPlus hm)
  have h : vectorKoszul hm = f.symm.toContinuousLinearMap.comp (K.comp e.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro x
    apply f.injective
    change finiteCopiesTranspose (vectorKoszul hm x) = f (f.symm (K (e x)))
    rw [f.apply_symm_apply]
    exact vectorKoszul_transpose hm x
  rw [h]
  exact f.symm.isFredholm.comp ((copiesOperator_fredholm _ (hardyPhysicalPlus_fredholm hm)).comp e.isFredholm)

private theorem vectorKoszul_indexTrace (hm : 0 < m) (S : Matrix V V ℂ) :
    fredholmIndexTrace (vectorKoszul hm) (faceAction 1 S).toLinearMap (faceAction (-1) S).toLinearMap
        (vectorKoszul_intertwines hm S) = S.trace := by
  let K := hardyPhysicalPlus hm
  let J₀ := hardyPhysicalSectorAction m 1
  let J₁ := hardyPhysicalSectorAction m (-1)
  let e : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m 1) ≃L[ℂ]
    HilbertCopies (HardyVectorSpace m (HardyParityFace m 1)) V := finiteCopiesTransposeEquiv
  let f : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m (-1)) ≃L[ℂ]
    HilbertCopies (HardyVectorSpace m (HardyParityFace m (-1))) V := finiteCopiesTransposeEquiv
  have h := linearIndexTrace_transport (vectorKoszul (V := V) hm).toLinearMap
    (copiesOperator (ι := V) K).toLinearMap e.toLinearEquiv f.toLinearEquiv
    (fun x => (vectorKoszul_transpose hm x).symm) (faceAction 1 S).toLinearMap
    (faceAction (-1) S).toLinearMap (finiteAmplificationAction S.mulVecLin J₀).toLinearMap
    (finiteAmplificationAction S.mulVecLin J₁).toLinearMap (vectorKoszul_intertwines hm S)
    (finiteAmplificationAction_intertwines K J₀ J₁ (hardyPhysicalPlus_intertwines hm) S.mulVecLin)
    (fun x => (transpose_faceAction 1 S x).symm) (fun x => (transpose_faceAction (-1) S x).symm)
  calc
    _ = fredholmIndexTrace (copiesOperator K) (finiteAmplificationAction S.mulVecLin J₀).toLinearMap
        (finiteAmplificationAction S.mulVecLin J₁).toLinearMap
        (finiteAmplificationAction_intertwines K J₀ J₁ (hardyPhysicalPlus_intertwines hm) S.mulVecLin) := h.symm
    _ = _ := by
      rw [copiesOperator_indexTrace K (hardyPhysicalPlus_fredholm hm) J₀ J₁
        (hardyPhysicalPlus_intertwines hm) S.mulVecLin,hardyPhysicalPlus_indexTrace hm,mul_one]
      exact Matrix.trace_toLin'_eq S

private theorem copiedSymbol_intertwines (c : ℂ) (A : Matrix V V C(HardySphere m,ℂ))
    (S : Matrix V V ℂ) (ht : ∀ x, sphereMatrixToeplitz A (hardyMatrixSignAction m S x) =
      hardyMatrixSignAction m 1 (sphereMatrixToeplitz A x))
    (x : HilbertCopies (HardyVectorSpace m V) (HardyParityFace m c)) :
    copiesOperator (sphereMatrixToeplitz A) (faceAction c S x) =
      faceAction c 1 (copiesOperator (sphereMatrixToeplitz A) x) :=
  finiteAmplificationAction_intertwines _ _ _ ht (faceCharacter (HardyParityFace m c) c) x

private theorem copiedSymbol_indexTrace (c : ℂ) (A : Matrix V V C(HardySphere m,ℂ))
    (S : Matrix V V ℂ) (ht : ∀ x, sphereMatrixToeplitz A (hardyMatrixSignAction m S x) =
      hardyMatrixSignAction m 1 (sphereMatrixToeplitz A x)) (hT : (sphereMatrixToeplitz A).IsFredholm) :
    fredholmIndexTrace (copiesOperator (sphereMatrixToeplitz A)) (faceAction c S).toLinearMap
      (faceAction c (1 : Matrix V V ℂ)).toLinearMap (copiedSymbol_intertwines c A S ht) =
        (c * (Fintype.card (HardyParityFace m c) : ℂ)) *
        fredholmIndexTrace (sphereMatrixToeplitz A) (hardyMatrixSignAction m S).toLinearMap
          (hardyMatrixSignAction m 1).toLinearMap ht := by
  rw [copiesOperator_indexTrace (sphereMatrixToeplitz A) hT (hardyMatrixSignAction m S)
    (hardyMatrixSignAction m 1) ht (faceCharacter (HardyParityFace m c) c)]
  simp [faceCharacter,LinearMap.trace_id]

end FaceAction

private theorem parityFace_card_add (m : ℕ) :
    Fintype.card (HardyParityFace m 1) + Fintype.card (HardyParityFace m (-1)) = 2^m := by
  classical
  let f : HardyParityFace m 1 ⊕ HardyParityFace m (-1) → KoszulFaces (Fin m) :=
    Sum.elim Subtype.val Subtype.val
  have hdisj (a : HardyParityFace m 1) (b : HardyParityFace m (-1)) : a.val ≠ b.val := by
    intro he
    have h := a.property
    rw [he,b.property] at h
    norm_num at h
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|b) (a'|b') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hdisj a b' h).elim
      · exact (hdisj a' b h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro s
      let t : ℂ := koszulFaceParity s
      have ht : t*t = 1 := by
        dsimp only [t]
        exact_mod_cast koszulFaceParity_sq s
      have hmul : (t-1)*(t+1) = 0 := by linear_combination ht
      rcases mul_eq_zero.mp hmul with h|h
      · exact ⟨Sum.inl ⟨s,sub_eq_zero.mp h⟩,rfl⟩
      · exact ⟨Sum.inr ⟨s,by change t = -1; linear_combination h⟩,rfl⟩
  simpa [KoszulFaces] using Fintype.card_congr (Equiv.ofBijective f hf)

/-- The index of the actual intertwining symbol satisfies the character
equation of the Hardy–Koszul square. -/
theorem hardy_sign_symbol_character {m : ℕ} (hm : 0 < m) {V : Type v} [Fintype V] [DecidableEq V]
    (A : Matrix V V C(HardySphere m,ℂ)) (S : Matrix V V ℂ) (hS : S*S = 1)
    (ht : ∀ x, sphereMatrixToeplitz A (hardyMatrixSignAction m S x) =
      hardyMatrixSignAction m 1 (sphereMatrixToeplitz A x)) (hT : (sphereMatrixToeplitz A).IsFredholm) :
    S.trace - (1 : Matrix V V ℂ).trace = (2:ℂ)^m *
      fredholmIndexTrace (sphereMatrixToeplitz A) (hardyMatrixSignAction m S).toLinearMap
        (hardyMatrixSignAction m 1).toLinearMap ht := by
  let T := sphereMatrixToeplitz A
  have h := fredholmIndexTrace_compact_square
    (vectorKoszul (V := V) hm) (copiesOperator (ι := HardyParityFace m 1) T)
    (copiesOperator (ι := HardyParityFace m (-1)) T) (vectorKoszul (V := V) hm)
    (faceAction 1 S) (faceAction (-1) S) (faceAction 1 (1 : Matrix V V ℂ)) (faceAction (-1) (1 : Matrix V V ℂ))
    (vectorKoszul_intertwines hm S) (copiedSymbol_intertwines 1 A S ht)
    (copiedSymbol_intertwines (-1) A S ht) (vectorKoszul_intertwines hm 1)
    (faceAction_involution 1 (by norm_num) S hS) (faceAction_involution (-1) (by norm_num) S hS)
    (faceAction_involution 1 (by norm_num) 1 (one_mul _)) (faceAction_involution (-1) (by norm_num) 1 (one_mul _))
    (vectorKoszul_fredholm hm) (copiesOperator_fredholm _ hT) (copiesOperator_fredholm _ hT)
    (vectorKoszul_fredholm hm) (hardyKoszulMatrix_compactSquare hm _ _ A)
  rw [copiedSymbol_indexTrace (-1) A S ht hT,vectorKoszul_indexTrace hm S,vectorKoszul_indexTrace hm 1,
    copiedSymbol_indexTrace 1 A S ht hT] at h
  have hcard : (Fintype.card (HardyParityFace m 1) : ℂ) + (Fintype.card (HardyParityFace m (-1)) : ℂ) =
    (2:ℂ)^m := by exact_mod_cast parityFace_card_add m
  rw [← hcard,add_mul]
  linear_combination h

/-- Every actual annihilator of the reduced complex sign line on the
quotient of this odd sphere is divisible by the indicated power of two. -/
theorem oddSphere_line_divisibility {m N : ℕ} (hm : 0 < m)
    (hann : N • (FiniteProjectorBundle.kClass (complexTautologicalLine (EuclideanSpace ℂ (Fin m))) -
      FiniteProjectorBundle.kClass (FiniteProjectorBundle.trivial
        (B := ProjectiveTestPlane (EuclideanSpace ℂ (Fin m))) ℂ)) = 0) : 2^(m-1) ∣ N := by
  obtain ⟨E,U,hU,hFred,ht⟩ := exists_stableSignToeplitz_equivariant hm N hann
  let A := operatorMatrixSymbol U hU
  let S := stableSourceSignMatrix N E.space
  let T := sphereMatrixToeplitz A
  let J := hardyMatrixSignAction m S
  let J' := hardyMatrixSignAction m (1 : Matrix (StableSignCoord N E.space) (StableSignCoord N E.space) ℂ)
  have hS := stableSourceSignMatrix_involution N E.space
  have h := hardy_sign_symbol_character hm A S hS ht hFred
  rw [stableSourceSignMatrix_trace N E.space,stableTargetSignMatrix_trace N E.space] at h
  have htrace : (-2 : ℂ) * N = 2^((m-1)+1) * fredholmIndexTrace T J.toLinearMap J'.toLinearMap ht := by
    rw [show m-1+1=m by omega]
    linear_combination h
  apply two_pow_dvd_of_fredholmIndexTrace T J.toLinearMap J'.toLinearMap ht hFred _ _ (m-1) N htrace
  · apply LinearMap.ext
    intro x
    exact hardyMatrixSignAction_involution m S hS x
  · apply LinearMap.ext
    intro x
    exact hardyMatrixSignAction_one_involution m x

#print axioms hardy_sign_symbol_character
#print axioms oddSphere_line_divisibility

end CriticalEmbedding.SignedPencils.P02

