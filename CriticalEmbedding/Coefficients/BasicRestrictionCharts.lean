import CriticalEmbedding.Coefficients.ComplexOrdinaryIncidence
import CriticalEmbedding.Coefficients.MaterialRawScores

/-! Restriction of a stress to the column span of the actual basic
firsts. A maximal minor of the basic matrix extends its selected columns
by coordinate vectors. In that frame a restricted rank-r symmetric
block is given by its principal pivot and a graph; the cross block and
the symmetric outside block are entirely free. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Matrix Function Module Continuation
open scoped Classical BigOperators ContDiff Topology

section Algebra

variable {K : Type*} [Field K] {n p t u r : ℕ}

abbrev BasicSplit (t u : ℕ) := Fin t ⊕ Fin u

abbrev BasicRestrictionParameters (K : Type*) (t u r : ℕ) :=
  ((Sym2 (Fin r) → K) × (Fin r → Fin (t-r) → K)) ×
    ((Fin t → Fin u → K) × (Sym2 (Fin u) → K))

private def pivotSquare (v : Sym2 (Fin r) → K) : Matrix (Fin r) (Fin r) K := fun i j => v (Sym2.mk i j)

private theorem pivotSquare_symm (v : Sym2 (Fin r) → K) : (pivotSquare v).IsSymm := by
  ext i j
  exact congrArg v (Sym2.eq_swap (a := j) (b := i))

private def readSymmetric {b : ℕ} (D : Matrix (Fin b) (Fin b) K) (hs : D.IsSymm) : Sym2 (Fin b) → K :=
  Sym2.lift ⟨fun i j => D i j,fun i j => hs.apply j i⟩

private def basicGraphRows (X : Fin r → Fin (t-r) → K) :
    Matrix (Fin r) (Fin r ⊕ Fin (t-r)) K := Matrix.fromCols 1 (Matrix.of X)

private def basicAffineSymRank (e : (Fin r ⊕ Fin (t-r)) ≃ Fin t)
    (v : Sym2 (Fin r) → K) (X : Fin r → Fin (t-r) → K) : Matrix (Fin t) (Fin t) K :=
  ((basicGraphRows (t := t) X).transpose * pivotSquare v * basicGraphRows (t := t) X).submatrix e.symm e.symm

private theorem basicAffineSymRank_symm (e : (Fin r ⊕ Fin (t-r)) ≃ Fin t)
    (v : Sym2 (Fin r) → K) (X : Fin r → Fin (t-r) → K) : (basicAffineSymRank e v X).IsSymm := by
  let C := basicGraphRows (t := t) X
  have ha : (pivotSquare v).transpose = pivotSquare v := pivotSquare_symm v
  have h : (C.transpose * pivotSquare v * C).IsSymm := by
    change (C.transpose * pivotSquare v * C).transpose = _
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,ha,Matrix.mul_assoc]
  exact h.submatrix e.symm

/-- An affine symmetric chart including the zero restriction. A
nonzero ambient stress can have zero restriction to its basic image. -/
private theorem exists_basicAffineSymRank (D : Matrix (Fin t) (Fin t) K) (hs : D.IsSymm) :
    ∃ (e : (Fin D.rank ⊕ Fin (t-D.rank)) ≃ Fin t) (v : Sym2 (Fin D.rank) → K)
      (X : Fin D.rank → Fin (t-D.rank) → K), basicAffineSymRank e v X = D := by
  obtain ⟨i,hi⟩ := Phase1Check.existsPrincipalPivot D hs
  obtain ⟨e,he⟩ := completeFirstPivot i
  let M := D.submatrix e e
  let A := M.submatrix Sum.inl Sum.inl
  let U := M.submatrix id Sum.inl
  let R := M.submatrix Sum.inl id
  let Z := M.submatrix Sum.inl Sum.inr
  have hp : A.det ≠ 0 := by
    have eq : A = D.submatrix i i := by ext x y; simp [A,M,he]
    rw [eq]
    exact hi
  have hAs := (hs.submatrix e).submatrix (Sum.inl : Fin D.rank → Fin D.rank ⊕ Fin (t-D.rank))
  let v := readSymmetric A hAs
  let X := A⁻¹ * Z
  let C := basicGraphRows (t := t) X
  have hAC : A * C = R := by
    change A * Matrix.fromCols 1 X = R
    rw [Matrix.mul_fromCols,Matrix.mul_one,show A*X = Z from Matrix.mul_nonsing_inv_cancel_left A Z
      (isUnit_iff_ne_zero.mpr hp)]
    ext a b
    cases b <;> rfl
  have hU : U = R.transpose := by ext a b; exact hs.apply _ _
  have hAinv : A⁻¹ * R = C := by
    rw [← hAC,Matrix.nonsing_inv_mul_cancel_left A C (isUnit_iff_ne_zero.mpr hp)]
  have hM := reconstructRectangularAtPivot M Function.Embedding.inl Function.Embedding.inl hp (D.rank_submatrix_le e e)
  change M = U * (A⁻¹ * R) at hM
  rw [hAinv,hU,← hAC,Matrix.transpose_mul] at hM
  have hAt : A.transpose = A := hAs
  rw [hAt] at hM
  refine ⟨e,v,X,?_⟩
  ext a b
  change (C.transpose * A * C) (e.symm a) (e.symm b) = _
  rw [← hM]
  simp [M]

/-- The first columns are the actual basic covectors. The remaining
columns are the standard coordinate vectors outside the pivot rows. -/
def basicComplementFrame (P : Matrix (Fin n) (Fin p) K) (e : BasicSplit t u ≃ Fin n)
    (j : Fin t ↪ Fin p) : Matrix (BasicSplit t u) (BasicSplit t u) K :=
  Matrix.fromBlocks (P.submatrix (fun i => e (.inl i)) j) 0
    (P.submatrix (fun b => e (.inr b)) j) 1

theorem basicComplementFrame_det (P : Matrix (Fin n) (Fin p) K) (e : BasicSplit t u ≃ Fin n)
    (j : Fin t ↪ Fin p) : (basicComplementFrame P e j).det = (P.submatrix (fun i => e (.inl i)) j).det := by
  rw [basicComplementFrame,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one]

/-- The same maximal basic minor realizes its actual column span.
The pivot list and its coordinate complements form a finite chart menu. -/
theorem exists_basicComplementFrame (P : Matrix (Fin n) (Fin p) K) :
    ∃ (e : BasicSplit P.rank (n-P.rank) ≃ Fin n) (j : Fin P.rank ↪ Fin p),
      (basicComplementFrame P e j).det ≠ 0 ∧
      Submodule.span K (range (P.submatrix id j).col) = Submodule.span K (range P.col) := by
  obtain ⟨i,j,hij⟩ := existsInvertibleRectangularPivot P
  obtain ⟨e,he⟩ := completeFirstPivot i
  have hsub : (P.submatrix (fun a => e (.inl a)) j) = P.submatrix i j := by ext a b; simp [he]
  have hr : (P.submatrix i j).rank = P.rank := by simpa using Matrix.rank_of_det_ne_zero hij
  have hle : Submodule.span K (range (P.submatrix id j).col) ≤ Submodule.span K (range P.col) :=
    Submodule.span_mono fun _ ⟨a,ha⟩ => ⟨j a,ha⟩
  refine ⟨e,j,by rwa [basicComplementFrame_det,hsub],Submodule.eq_of_le_of_finrank_le hle ?_⟩
  calc
    _ = P.rank := P.rank_eq_finrank_span_cols.symm
    _ = (P.submatrix i j).rank := hr.symm
    _ ≤ (P.submatrix id j).rank := (P.submatrix id j).rank_submatrix_le i id
    _ = _ := (P.submatrix id j).rank_eq_finrank_span_cols

/-- The intrinsic pulled-back matrix on the given list of basic firsts.
The list may have a one-dimensional relation. -/
def basicStressRestriction (P : Matrix (Fin n) (Fin p) K) (Q : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin p) (Fin p) K := P.transpose * Q * P

private def basicFrameBlocks (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t)
    (w : BasicRestrictionParameters K t u r) : Matrix (BasicSplit t u) (BasicSplit t u) K :=
  Matrix.fromBlocks (basicAffineSymRank f w.1.1 w.1.2) (Matrix.of w.2.1) (Matrix.of w.2.1).transpose
    (pivotSquare w.2.2)

/-- The chart is polynomial, also outside its chosen nonzero basic
minor. Its adjugate avoids differentiating a choice of inverse. -/
def basicRestrictionChart (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (P : Matrix (Fin n) (Fin p) K)
    (w : BasicRestrictionParameters K t u r) : Matrix (Fin n) (Fin n) K :=
  let F := basicComplementFrame P e j
  (F.adjugate.transpose * basicFrameBlocks f w * F.adjugate).submatrix e.symm e.symm

theorem basicRestrictionChart_symm (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (P : Matrix (Fin n) (Fin p) K)
    (w : BasicRestrictionParameters K t u r) : (basicRestrictionChart e j f P w).IsSymm := by
  let F := (basicComplementFrame P e j).adjugate
  let B := basicFrameBlocks f w
  have hB : B.IsSymm := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact (basicAffineSymRank_symm f w.1.1 w.1.2).apply _ _
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => rfl
      | inr b => exact (pivotSquare_symm w.2.2).apply _ _
  have hs : (F.transpose * B * F).IsSymm := by
    change B.transpose = B at hB
    change (F.transpose * B * F).transpose = _
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hB,Matrix.mul_assoc]
  exact hs.submatrix e.symm

private theorem actualBasicBlock (P : Matrix (Fin n) (Fin p) K) (Q : Matrix (Fin n) (Fin n) K)
    (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p) :
    let F := basicComplementFrame P e j
    (F.transpose * Q.submatrix e e * F).submatrix Sum.inl Sum.inl = (basicStressRestriction P Q).submatrix j j := by
  intro F
  ext a b
  have hcol (v : BasicSplit t u) (k : Fin t) : F v (.inl k) = P (e v) (j k) := by cases v <;> rfl
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,hcol,basicStressRestriction]
  have hterm (v) := e.sum_comp (fun w => P w (j a) * Q w v)
  simp_rw [hterm]
  exact e.sum_comp (fun v => (∑ w, P w (j a) * Q w v) * P v (j b))

/-- Exact coverage on the chosen basic pivot, including a zero inside
block with arbitrary nonzero outside entries. The actual restrictions
to all prescribed basic columns may be used for the rank bound. -/
theorem exists_basicRestrictionChart (P : Matrix (Fin n) (Fin p) K) (Q : Matrix (Fin n) (Fin n) K)
    (hs : Q.IsSymm) (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p)
    (hp : (basicComplementFrame P e j).det ≠ 0) :
    ∃ r ≤ (basicStressRestriction P Q).rank, ∃ (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t)
      (w : BasicRestrictionParameters K t u r), basicRestrictionChart e j f P w = Q := by
  let F := basicComplementFrame P e j
  let s := F.det * F.det
  have hs₀ : s ≠ 0 := mul_ne_zero hp hp
  let Q₀ := Q.submatrix e e
  let B := s⁻¹ • (F.transpose * Q₀ * F)
  have hB : B.IsSymm := by
    have h₀ : Q₀.transpose = Q₀ := hs.submatrix e
    change (s⁻¹ • (F.transpose * Q₀ * F)).transpose = s⁻¹ • (F.transpose * Q₀ * F)
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,h₀,Matrix.mul_assoc]
  let A := B.submatrix Sum.inl Sum.inl
  have hA : A = s⁻¹ • (basicStressRestriction P Q).submatrix j j := by
    change s⁻¹ • (F.transpose * Q₀ * F).submatrix Sum.inl Sum.inl = _
    rw [actualBasicBlock P Q e j]
  have hr : A.rank ≤ (basicStressRestriction P Q).rank := by
    rw [hA,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hs₀))]
    exact (basicStressRestriction P Q).rank_submatrix_le j j
  obtain ⟨f,v,X,hX⟩ := exists_basicAffineSymRank A (hB.submatrix Sum.inl)
  let D := B.submatrix Sum.inr Sum.inr
  let w : BasicRestrictionParameters K t u A.rank := ((v,X),(B.submatrix Sum.inl Sum.inr,readSymmetric D (hB.submatrix Sum.inr)))
  have he : basicFrameBlocks f w = B := by
    ext a b
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrFun (congrFun hX a) b
      | inr b => rfl
    | inr a =>
      cases b with
      | inl b => exact hB.apply _ _
      | inr b => rfl
  have hcong : F.adjugate.transpose * (F.transpose * Q₀ * F) * F.adjugate = s • Q₀ := by
    calc
      _ = (F * F.adjugate).transpose * Q₀ * (F * F.adjugate) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = s • Q₀ := by
        simp only [Matrix.mul_adjugate,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,
          Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul,s]
  have hrecover : F.adjugate.transpose * B * F.adjugate = Q₀ := by
    change F.adjugate.transpose * (s⁻¹ • (F.transpose * Q₀ * F)) * F.adjugate = Q₀
    rw [Matrix.mul_smul,Matrix.smul_mul,hcong,smul_smul,inv_mul_cancel₀ hs₀,one_smul]
  refine ⟨A.rank,hr,f,w,?_⟩
  change (F.adjugate.transpose * basicFrameBlocks f w * F.adjugate).submatrix e.symm e.symm = Q
  rw [he,hrecover]
  ext a b
  simp [Q₀]

private theorem triangular_add (a b : ℕ) :
    (a+b+1).choose 2 = (a+1).choose 2 + a*b + (b+1).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h₁ : (a+b+1+1).choose 2=(a+b+1).choose 1+(a+b+1).choose 2 := Nat.choose_succ_succ (a+b+1) 1
    have h₂ : (b+1+1).choose 2=(b+1).choose 1+(b+1).choose 2 := Nat.choose_succ_succ (b+1) 1
    simp only [Nat.choose_one_right] at h₁ h₂
    change (a+b+1+1).choose 2=(a+1).choose 2+a*(b+1)+(b+1+1).choose 2
    rw [h₁,h₂,Nat.mul_succ,ih]
    omega

theorem basicRestrictionParameters_finrank (K : Type*) [Field K] (t u r : ℕ) :
    Module.finrank K (BasicRestrictionParameters K t u r) =
      (r+1).choose 2 + r*(t-r) + (t*u + (u+1).choose 2) := by
  have hs (a : ℕ) : Module.finrank K (Sym2 (Fin a) → K) = (a+1).choose 2 := by
    simp only [Module.finrank_pi,Sym2.card,Fintype.card_fin]
  have hm (a b : ℕ) : Module.finrank K (Fin a → Fin b → K) = a*b := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  simp only [BasicRestrictionParameters,Module.finrank_prod,hs,hm]

theorem basicRestrictionParameters_codimension (K : Type*) [Field K] {t u r : ℕ} (hr : r ≤ t) :
    Module.finrank K (BasicRestrictionParameters K t u r) + (t-r+1).choose 2 = (t+u+1).choose 2 := by
  rw [basicRestrictionParameters_finrank]
  have h := triangular_add r (t-r)
  rw [Nat.add_sub_of_le hr] at h
  have h' := triangular_add t u
  omega

theorem complexBasicRestrictionParameters_realDimension {t u r : ℕ} (hr : r ≤ t) :
    Module.finrank ℝ (BasicRestrictionParameters ℂ t u r) + 2*(t-r+1).choose 2 = 2*(t+u+1).choose 2 := by
  rw [finrank_real_of_complex]
  have h := basicRestrictionParameters_codimension ℂ (u := u) hr
  omega

end Algebra

private local instance basicMatrixPiNorm {I J K : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup K] :
    NormedAddCommGroup (Matrix I J K) := inferInstanceAs (NormedAddCommGroup (I → J → K))
private local instance basicMatrixPiSpace {I J K : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup K] [NormedSpace ℝ K] : NormedSpace ℝ (Matrix I J K) :=
  inferInstanceAs (NormedSpace ℝ (I → J → K))

section Smooth

variable {K X : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {n p t u r : ℕ}

private theorem basicSmoothDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι K) (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) :
    ContDiff ℝ ∞ (fun z => (A z).det) := by
  have hprod (σ : Equiv.Perm ι) (S : Finset ι) : ContDiff ℝ ∞ (fun z => ∏ a ∈ S, A z (σ a) a) := by
    induction S using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : X => (1 : K)))
    | insert a S ha ih => simpa [Finset.prod_insert ha] using (hA (σ a) a).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)

private theorem basicSmoothAdj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : X → Matrix ι ι K) (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (i j : ι) :
    ContDiff ℝ ∞ (fun z => (A z).adjugate i j) := by
  simp_rw [Matrix.adjugate_apply]
  apply basicSmoothDet
  intro v b
  by_cases hv : v = j
  · subst v
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne hv] using hA v b

/-- Real smoothness holds on the entire affine marking space for either
real or complex symmetric witnesses. The two versions use the same
polynomial formulas in the basic firsts. -/
theorem contDiff_basicRestrictionChart (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) :
    ContDiff ℝ ∞ (fun z : Matrix (Fin n) (Fin p) K × BasicRestrictionParameters K t u r =>
      basicRestrictionChart e j f z.1 z.2) := by
  let Z := Matrix (Fin n) (Fin p) K × BasicRestrictionParameters K t u r
  let F (z : Z) := basicComplementFrame z.1 e j
  have hF (a b : BasicSplit t u) : ContDiff ℝ ∞ (fun z => F z a b) := by
    cases b with
    | inl b =>
      have hc : ContDiff ℝ ∞ (fun z : Z => z.1 (e a) (j b)) :=
        (contDiff_apply ℝ (fun _ : Fin p => K) (j b)).comp
          ((contDiff_apply ℝ (fun _ : Fin n => Fin p → K) (e a)).comp contDiff_fst)
      cases a <;> exact hc
    | inr b => cases a <;> exact contDiff_const
  have hAdj := basicSmoothAdj F hF
  have hgraph (a : Fin r) (b : Fin r ⊕ Fin (t-r)) :
      ContDiff ℝ ∞ (fun z : Z => basicGraphRows (t := t) z.2.1.2 a b) := by
    cases b with
    | inl b => exact contDiff_const
    | inr b => change ContDiff ℝ ∞ (fun z : Z => z.2.1.2 a b); fun_prop
  have hpivot (a b : Fin r) : ContDiff ℝ ∞ (fun z : Z => pivotSquare z.2.1.1 a b) := by
    change ContDiff ℝ ∞ (fun z : Z => z.2.1.1 (Sym2.mk a b))
    fun_prop
  have hB (a b : BasicSplit t u) : ContDiff ℝ ∞ (fun z : Z => basicFrameBlocks f z.2 a b) := by
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change ContDiff ℝ ∞ (fun z : Z => ((basicGraphRows (t := t) z.2.1.2).transpose *
          pivotSquare z.2.1.1 * basicGraphRows (t := t) z.2.1.2) (f.symm a) (f.symm b))
        simp only [Matrix.mul_apply,Matrix.transpose_apply]
        exact ContDiff.sum fun k _ => (ContDiff.sum fun l _ => (hgraph l (f.symm a)).mul (hpivot l k)).mul
          (hgraph k (f.symm b))
      | inr b => change ContDiff ℝ ∞ (fun z : Z => z.2.2.1 a b); fun_prop
    | inr a =>
      cases b with
      | inl b => change ContDiff ℝ ∞ (fun z : Z => z.2.2.1 b a); fun_prop
      | inr b => change ContDiff ℝ ∞ (fun z : Z => z.2.2.2 (Sym2.mk a b)); fun_prop
  apply contDiff_pi.mpr
  intro a
  apply contDiff_pi.mpr
  intro b
  change ContDiff ℝ ∞ (fun z : Z =>
    ((F z).adjugate.transpose * basicFrameBlocks f z.2 * (F z).adjugate) (e.symm a) (e.symm b))
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiff.sum fun k _ => (ContDiff.sum fun l _ => (hAdj l (e.symm a)).mul (hB l k)).mul (hAdj k (e.symm b))

/-- No marking direction is spent holding the basic data fixed. On the
original parameter slice the product derivative of the basic reader
and its actual chart marking vanishes in precisely those directions. -/
theorem basicRestrictionChart_fixed_direction (e : BasicSplit t u ≃ Fin n) (j : Fin t ↪ Fin p)
    (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (P : X → Matrix (Fin n) (Fin p) K)
    (w : X → BasicRestrictionParameters K t u r) (z v : X)
    (hP : DifferentiableAt ℝ P z) (hw : DifferentiableAt ℝ w z)
    (hzP : fderiv ℝ P z v = 0) (hzw : fderiv ℝ w z v = 0) :
    fderiv ℝ (fun x => basicRestrictionChart e j f (P x) (w x)) z v = 0 := by
  let read := fun x : X => (P x,w x)
  let chart := fun d : Matrix (Fin n) (Fin p) K × BasicRestrictionParameters K t u r =>
    basicRestrictionChart e j f d.1 d.2
  have sm : ContDiff ℝ ∞ chart := contDiff_basicRestrictionChart (K := K) e j f
  have hc : DifferentiableAt ℝ chart (read z) := sm.differentiable (by simp) (read z)
  have hread : HasFDerivAt read ((fderiv ℝ P z).prod (fderiv ℝ w z)) z :=
    HasFDerivAt.prodMk (f₁ := P) (f₂ := w) hP.hasFDerivAt hw.hasFDerivAt
  have h := (hc.hasFDerivAt.comp z hread).fderiv
  rw [show fderiv ℝ (fun x => basicRestrictionChart e j f (P x) (w x)) z = _ from h]
  change fderiv ℝ chart (read z) (fderiv ℝ P z v,fderiv ℝ w z v) = _
  rw [hzP,hzw]
  exact map_zero _

end Smooth

/-- The two fields use the very same minor of the real basic matrix. -/
theorem exists_sharedRealBasicPivot {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) :
    ∃ (e : BasicSplit P.rank (n-P.rank) ≃ Fin n) (j : Fin P.rank ↪ Fin k),
      (basicComplementFrame P e j).det ≠ 0 ∧
      (basicComplementFrame (P.map (algebraMap ℝ ℂ)) e j).det ≠ 0 ∧
      Submodule.span ℝ (range (P.submatrix id j).col) = Submodule.span ℝ (range P.col) := by
  obtain ⟨e,j,hp,hspan⟩ := exists_basicComplementFrame P
  refine ⟨e,j,hp,?_,hspan⟩
  rw [basicComplementFrame_det] at hp ⊢
  let φ := algebraMap ℝ ℂ
  have he : ((P.map φ).submatrix (fun a => e (.inl a)) j).det =
      φ (P.submatrix (fun a => e (.inl a)) j).det := (φ.map_det _).symm
  rw [he]
  exact (map_ne_zero φ).mpr hp

section Affine

open Manifold CriticalEmbedding.Incidence MeasureTheory
open scoped AtlasParameterInstances

variable {K E H M N : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N]
  {p n k m t u r : ℕ}

/-- The fixed basis used for the original affine jet spray. Its basic
columns are read over either field by the corresponding scalar inclusion. -/
def basicColumnRead (ι : ℝ →L[ℝ] K) (n k : ℕ) :
    (Fin k → ℝ × (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin k) K :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun j =>
    ι.comp ((ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp (ContinuousLinearMap.proj j)))

theorem basicColumnRead_affine (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N)
    (f₀ : N → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (c : M) (names : Fin k ⊕ Fin m ↪ N)
    (z : (Fin p → ℝ) × E) (ι : ℝ →L[ℝ] K) :
    basicColumnRead ι n k (specialJetReadout names (affineMaterialReadings A coords f₀ b c z)) =
      (Matrix.of (affineIndependentFirstMatrix A coords f₀ b (Function.Embedding.inl.trans names) c z)).map ι := rfl

/-- For a single chart marking the genuine named affine firsts supply
arbitrary simultaneous ordinary variations at fixed basic matrix and
fixed stress. Coordinates may use the real identity or complexification. -/
theorem affineBasicChart_ordinary_lifts (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (c : M) (names : Fin k ⊕ Fin m ↪ N) (ι : ℝ →L[ℝ] K) (e : BasicSplit t u ≃ Fin n)
    (j : Fin t ↪ Fin k) (f : (Fin r ⊕ Fin (t-r)) ≃ Fin t) (w : BasicRestrictionParameters K t u r)
    (z : (Fin p → ℝ) × E) (hz : z.2 ∈ (extChartAt I c).target) (v : Fin m → Fin n → ℝ) :
    let raw := affineMaterialReadings A coords f₀ b c
    let basic := fun a => basicColumnRead ι n k (specialJetReadout names (raw a))
    let jet := fun a => ordinaryFirstReadout names (raw a)
    let D := fun a => basicRestrictionChart e j f (basic a) w
    ∃ y : Fin p → ℝ, fderiv ℝ jet z (y,0) = v ∧ fderiv ℝ D z (y,0) = 0 := by
  intro raw basic jet D
  have hreg := affineMaterialReadings_regular A coords f₀ hf b c
  have hz' : z ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target := ⟨mem_univ _,hz⟩
  have hd : DifferentiableAt ℝ raw z :=
    (hreg.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds hz')).differentiableAt (by simp)
  let specRead := specialJetReadout (E := Fin n → ℝ) names
  let ordRead := ordinaryFirstReadout (E := Fin n → ℝ) names
  let spec := fun a => specRead (raw a)
  have hspec : DifferentiableAt ℝ spec z :=
    DifferentiableAt.comp (g := fun q => specRead q) (f := raw) z specRead.differentiableAt hd
  have hjet : DifferentiableAt ℝ jet z :=
    DifferentiableAt.comp (g := fun q => ordRead q) (f := raw) z ordRead.differentiableAt hd
  let incl (y : Fin p → ℝ) := (y,z.2)
  have hs : HasFDerivAt incl (ContinuousLinearMap.inl ℝ (Fin p → ℝ) E) z.1 :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
  have sliced : DifferentiableAt ℝ (raw ∘ incl) z.1 :=
    DifferentiableAt.comp (g := raw) (f := incl) z.1 hd hs.differentiableAt
  obtain ⟨y,hy,hy'⟩ := selectOrdinaryFirsts_fix_special names (raw ∘ incl) z.1 sliced (hreg.2 z hz') v
  let incL := ContinuousLinearMap.inl ℝ (Fin p → ℝ) E
  have specSlice : HasFDerivAt (spec ∘ incl) ((fderiv ℝ spec z).comp incL) z.1 :=
    HasFDerivAt.comp (g := spec) (f := incl) z.1 hspec.hasFDerivAt hs
  have jetSlice : HasFDerivAt (jet ∘ incl) ((fderiv ℝ jet z).comp incL) z.1 :=
    HasFDerivAt.comp (g := jet) (f := incl) z.1 hjet.hasFDerivAt hs
  change fderiv ℝ (spec ∘ incl) z.1 y=0 at hy
  change fderiv ℝ (jet ∘ incl) z.1 y=v at hy'
  rw [specSlice.fderiv] at hy
  rw [jetSlice.fderiv] at hy'
  have hfix : fderiv ℝ spec z (y,0)=0 := hy
  have hbasic : HasFDerivAt basic ((basicColumnRead ι n k).comp (fderiv ℝ spec z)) z :=
    (basicColumnRead ι n k).hasFDerivAt.comp z hspec.hasFDerivAt
  refine ⟨y,hy',?_⟩
  apply basicRestrictionChart_fixed_direction e j f basic (fun _ => w) z (y,0) hbasic.differentiableAt (differentiableAt_const w)
  · rw [hbasic.fderiv]
    change basicColumnRead ι n k (fderiv ℝ spec z (y,0)) = _
    rw [hfix,map_zero]
  · rw [(hasFDerivAt_const (𝕜 := ℝ) w z).fderiv]
    rfl

/-- The two possible basic ranks on every named chart of the elected
basic map. The same real pivot and the same supplementary coordinate
vectors work for complex stresses. -/
theorem ae_affineBasicRestrictionPivots (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (hdim : Module.finrank ℝ E = n) (names : Fin (n/20) ↪ N) :
    ∀ᵐ h ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers, ∀ y ∈ (extChartAt I c.val).target,
      let P := Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c.val (h,y))
      (P.rank = n/20 ∨ P.rank = n/20-1) ∧
      ∃ (e : BasicSplit P.rank (n-P.rank) ≃ Fin n) (j : Fin P.rank ↪ Fin (n/20)),
        (basicComplementFrame P e j).det ≠ 0 ∧ (basicComplementFrame (P.map (algebraMap ℝ ℂ)) e j).det ≠ 0 ∧
        Submodule.span ℝ (range (P.submatrix id j).col) = Submodule.span ℝ (range P.col) := by
  let P (c : A.centers) (h : Fin p → ℝ) (y : E) := Matrix.of (affineIndependentFirstMatrix A coords f₀ b names c.val (h,y))
  have hall : ∀ᵐ h ∂(volume : Measure (Fin p → ℝ)), ∀ c : A.centers, ∀ y ∈ (extChartAt I c.val).target,
      n/20-1 ≤ (P c h y).rank := by
    by_cases ht : n/20 < 2
    · exact Filter.Eventually.of_forall fun _ _ _ _ => by omega
    · let R := n/20-2
      have hfee : Module.finrank ℝ E < (n-R)*(n/20-R) := by
        have hr : n/20-R = 2 := by dsimp [R]; omega
        rw [hdim,hr]
        dsimp [R]
        omega
      let bad (c : A.centers) := {h : Fin p → ℝ | ∃ y ∈ (extChartAt I c.val).target, (P c h y).rank ≤ R}
      have hz (c : A.centers) : volume (bad c) = 0 := affineIndependentRankProjectionNull A coords f₀ hf b names c.val hfee
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hz)] with h hh
      intro c y hy
      have hn : ¬ (P c h y).rank ≤ R := fun hl => hh (mem_iUnion.mpr ⟨c,y,hy,hl⟩)
      dsimp [R] at hn
      omega
  filter_upwards [hall] with h hh
  intro c y hy
  let B := P c h y
  have htop : B.rank ≤ n/20 := B.rank_le_width
  have hlo := hh c y hy
  change n/20-1 ≤ B.rank at hlo
  exact ⟨by change B.rank = _ ∨ B.rank = _; omega,exists_sharedRealBasicPivot B⟩

end Affine

#print axioms exists_basicRestrictionChart
#print axioms basicRestrictionParameters_codimension
#print axioms complexBasicRestrictionParameters_realDimension
#print axioms affineBasicChart_ordinary_lifts
#print axioms ae_affineBasicRestrictionPivots

end CriticalEmbedding.Coefficients
