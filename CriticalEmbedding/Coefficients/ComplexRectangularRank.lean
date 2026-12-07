import CriticalEmbedding.Coefficients.ComplexSliceRank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A moving complex kernel plane for bounded sparse ranks

In formal ranks 17 through 10000 an isotropic effective sample has at
least nine independent kernel vectors. Its nine-dimensional kernel
subplane is placed in a genuine graph chart. This adds at most 89919
complex coordinates, an absolute constant. The resulting 9a equations
are linear in the effective sample and have full complex rank. Their
restriction to the real perturbations pays all real marking coordinates.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set MeasureTheory Module Continuation
open scoped Classical BigOperators ContDiff Topology

section KernelPlane

variable {K : Type*} [Field K] {a r b : ℕ}

/-- A full b-plane in the actual kernel is represented by a coordinate
graph. The argument works over real or complex material fields. -/
theorem exists_graphInSampleKernel (Y : Matrix (Fin a) (Fin r) K)
    (hd : b ≤ Module.finrank K Y.mulVecLin.ker) :
    ∃ (j : Fin b ↪ Fin r) (T : Matrix (Fin b) (Fin (r-b)) K),
      Y * (materialGraphPlane (completeFirstPivot j).choose T).transpose = 0 := by
  classical
  let B := Module.finBasis K Y.mulVecLin.ker
  let w := Fin.castLEEmb hd
  let H := Matrix.of (fun (l : Fin r) (j : Fin b) => (B (w j)).val l)
  have hli : LinearIndependent K H.col :=
    (B.linearIndependent.comp w w.injective).map' Y.mulVecLin.ker.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hH : H.transpose.rank = b := by
    rw [H.rank_transpose]
    change Module.finrank K (LinearMap.range H.mulVecLin) = b
    rw [LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_iff.mpr hli),Module.finrank_fin_fun]
  have hz : Y*H = 0 := by
    ext i j
    exact congrFun (show Y.mulVec (B (w j)).val = 0 from (B (w j)).property) i
  obtain ⟨j,T,hp,he⟩ := exists_materialGraphPlane H.transpose hH
  let A := H.transpose.submatrix id j
  let G := materialGraphPlane (completeFirstPivot j).choose T
  have h : Y * G.transpose * A.transpose = 0 := by
    rw [Matrix.mul_assoc,← Matrix.transpose_mul,← he,Matrix.transpose_transpose,hz]
  refine ⟨j,T,?_⟩
  have hunit : IsUnit A.transpose.det := isUnit_iff_ne_zero.mpr (by simpa using hp)
  calc
    Y * G.transpose = (Y * G.transpose * A.transpose) * A.transpose⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right A.transpose _ hunit).symm
    _ = 0 := by rw [h, Matrix.zero_mul]

/-- The Gram zero and the actual sparse central form give the nine
kernel directions even when the material restriction has smaller rank. -/
theorem nineGraphOfIsotropicSample (F : Matrix (Fin r) (Fin r) K) (hF : F.det ≠ 0)
    (Y : Matrix (Fin a) (Fin r) K) (hY : Y*F*Y.transpose = 0) (hr : 17 ≤ r) :
    ∃ (j : Fin 9 ↪ Fin r) (T : Matrix (Fin 9) (Fin (r-9)) K),
      Y * (materialGraphPlane (completeFirstPivot j).choose T).transpose = 0 := by
  have hc := isotropicEffectiveRank F hF Y hY
  have h := Y.mulVecLin.finrank_range_add_finrank_ker
  change Y.rank + Module.finrank K Y.mulVecLin.ker = _ at h
  rw [Module.finrank_fin_fun] at h
  exact exists_graphInSampleKernel Y (by omega)

/-- Multiplication by a kernel graph transpose supplies every one of
its b material normal columns, before restricting back to real inputs. -/
theorem graphKernelNormal_surjective (e : (Fin b ⊕ Fin (r-b)) ≃ Fin r)
    (T : Matrix (Fin b) (Fin (r-b)) K) :
    Function.Surjective (fun Y : Matrix (Fin a) (Fin r) K => Y * (materialGraphPlane e T).transpose) := by
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e T
  intro W
  refine ⟨W*R.transpose,?_⟩
  change (W * R.transpose) * (materialGraphPlane e T).transpose = W
  rw [Matrix.mul_assoc,← Matrix.transpose_mul,hR,Matrix.transpose_one,Matrix.mul_one]

end KernelPlane

/-- Absolute real bill for the added nine-dimensional graph, as well as
the moving material graph, sparse projective rows, markings and torus.
Each complex graph coefficient contributes two real dimensions. -/
theorem nineGraph_realBudget (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a ≤ n, n-2 ≤ a →
      ∀ Δ ≤ C*(Nat.sqrt n+1), ∀ r ≤ 10000,
      n+n/20+C*(Nat.sqrt n+1) + 2*(a*(n-a)) + 2*(r*(Δ+1)-1) + 2*(9*(r-9)) < 9*a := by
  let B := 30000*(C+1)
  obtain ⟨n₁,h₁⟩ := inertiaSquareRootReserve B
  refine ⟨max 200000 n₁,?_⟩
  intro n hn a ha ha' Δ hΔ r hr
  have hbig : 200000 ≤ n := (le_max_left _ _).trans hn
  have hs := h₁ n ((le_max_right _ _).trans hn) (B*(Nat.sqrt n+1)) le_rfl
  have h₀ : Δ+1 ≤ (C+1)*(Nat.sqrt n+1) := by nlinarith
  have hrow := Nat.mul_le_mul hr h₀
  have hsum : 2*(r*(Δ+1))+C*(Nat.sqrt n+1) ≤ B*(Nat.sqrt n+1) := by
    dsimp [B]
    nlinarith
  have hgrass := Nat.mul_le_mul ha (by omega : n-a ≤ 2)
  omega

section RegisterMatrix

variable {K O A B L R U J : Type*} [Field K] [Fintype L] [Fintype R] [Fintype U] [Fintype J]

/-- The numerical synthesis written once as an ordinary rectangular
matrix on the genuine register inputs. -/
def registerCoefficientMatrix (oL : Matrix O L K) (oR : Matrix O R K) (oU : Matrix O U K)
    (left : Matrix A L K) (right : Matrix B R K) :
    Matrix (RegisteredNames O A B J) (RegisteredInputs L R U J) K :=
  Sum.elim (fun i => Sum.elim (oL i) (Sum.elim (oR i) (Sum.elim (oU i) 0)))
    (Sum.elim (fun i => Sum.elim (left i) 0)
      (Sum.elim (fun i => Sum.elim 0 (Sum.elim (right i) 0))
        (fun i => Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Pi.single i 1))))))

theorem registerCoefficientMatrix_mul {n : ℕ}
    (oL : Matrix O L K) (oR : Matrix O R K) (oU : Matrix O U K)
    (left : Matrix A L K) (right : Matrix B R K) (raw : RegisteredInputs L R U J → Fin n → K) :
    registerCoefficientMatrix oL oR oU left right * Matrix.of raw =
      Matrix.of (registerSynthesis oL oR oU left right raw) := by
  classical
  ext i j
  change (∑ h : RegisteredInputs L R U J, registerCoefficientMatrix oL oR oU left right i h * raw h j) =
    registerSynthesis oL oR oU left right raw i j
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rcases i with i | (i | (i | i))
  · change _ = ((∑ l : L, oL i l * raw (.inl l) j) + (∑ t : R, oR i t * raw (.inr (.inl t)) j)) +
      (∑ u : U, oU i u * raw (.inr (.inr (.inl u))) j)
    simp [registerCoefficientMatrix,add_assoc]
  · change _ = ∑ l : L, left i l * raw (.inl l) j
    simp [registerCoefficientMatrix]
  · change _ = ∑ t : R, right i t * raw (.inr (.inl t)) j
    simp [registerCoefficientMatrix]
  · change _ = raw (.inr (.inr (.inr i))) j
    simp [registerCoefficientMatrix,Pi.single_apply]

end RegisterMatrix

section Normal

variable {I O : Type*} [Fintype I] [Fintype O] {p n v a r : ℕ}

abbrev ComplexNineMarks (n a : ℕ) (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v)
    (z : SparsePivotSlots star i) :=
  (Fin a → Fin (n-a) → ℂ) ×
    (SparseWitnessCoordinates ℂ star i z × (Fin 9 → Fin (r-9) → ℂ))

private def unpackComplexRows (idx : I × Fin n ≃ Fin p) :
    (Fin p → ℂ) →L[ℂ] (I → Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (idx (i,j))

private def complexRowsInOrder (ord : Fin v ≃ O) :
    (O → Fin n → ℂ) →L[ℂ] (Fin n → Fin v → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.proj (ord j))

private def mulComplexLeft {u w t : Type*} [Fintype u] [Fintype w] [Fintype t]
    (A : Matrix u w ℂ) : (w → t → ℂ) →L[ℂ] (u → t → ℂ) :=
  ({ toFun := fun X => A * Matrix.of X
     map_add' := fun X Y => Matrix.mul_add A X Y
     map_smul' := fun s X => Matrix.mul_smul A s X } : (w → t → ℂ) →ₗ[ℂ] (u → t → ℂ)).toContinuousLinearMap

private def mulComplexRight {u w t : Type*} [Fintype u] [Fintype w] [Fintype t]
    (A : Matrix w t ℂ) : (u → w → ℂ) →L[ℂ] (u → t → ℂ) :=
  ({ toFun := fun X => Matrix.of X * A
     map_add' := fun X Y => Matrix.add_mul X Y A
     map_smul' := fun s X => Matrix.smul_mul s X A } : (u → w → ℂ) →ₗ[ℂ] (u → t → ℂ)).toContinuousLinearMap

/-- The nine complex normal columns, as a true continuous complex-linear
map on the original uncompressed array at a fixed graph and witness. -/
def complexNineNormal (idx : I × Fin n ≃ Fin p) (ord : Fin v ≃ O) (C : Matrix O I ℂ)
    (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n) (f : (Fin 9 ⊕ Fin (r-9)) ≃ Fin r)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (m : ComplexNineMarks n a star i z) :
    (Fin p → ℂ) →L[ℂ] (Fin a → Fin 9 → ℂ) :=
  (mulComplexRight (materialGraphPlane f m.2.2).transpose).comp
    ((mulComplexRight (sparseWitnessRows star i z m.2.1).transpose).comp
      ((mulComplexLeft (materialGraphPlane e m.1)).comp ((complexRowsInOrder ord).comp
        ((mulComplexLeft C).comp (unpackComplexRows idx)))))

theorem complexNineNormal_apply (idx : I × Fin n ≃ Fin p) (ord : Fin v ≃ O) (C : Matrix O I ℂ)
    (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n) (f : (Fin 9 ⊕ Fin (r-9)) ≃ Fin r)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (m : ComplexNineMarks n a star i z) (x : Fin p → ℂ) :
    complexNineNormal idx ord C e f star i z m x =
      materialGraphPlane e m.1 * ((C * (Matrix.of fun j t => x (idx (j,t)))).transpose.submatrix id ord) *
        (sparseWitnessRows star i z m.2.1).transpose * (materialGraphPlane f m.2.2).transpose := rfl

theorem contDiff_complexProduct {X u w t : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Fintype u] [Fintype w] [Fintype t] (A : X → Matrix u w ℂ) (B : X → Matrix w t ℂ)
    (hA : ContDiff ℂ ∞ (fun x i j => A x i j)) (hB : ContDiff ℂ ∞ (fun x i j => B x i j)) :
    ContDiff ℂ ∞ (fun x i j => (A x * B x) i j) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro l
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun t _ => (contDiff_pi.mp (contDiff_pi.mp hA j) t).mul
    (contDiff_pi.mp (contDiff_pi.mp hB t) l)

theorem contDiff_complexGraph {n a d : ℕ} (e : (Fin a ⊕ Fin d) ≃ Fin n) :
    ContDiff ℂ ∞ (fun (T : Fin a → Fin d → ℂ) i j => materialGraphPlane e (Matrix.of T) i j) := by
  apply contDiff_pi.mpr
  intro s
  apply contDiff_pi.mpr
  intro l
  obtain ⟨j,rfl⟩ := e.surjective l
  cases j with
  | inl j =>
    simp only [materialGraphPlane,Matrix.submatrix_apply,Equiv.symm_apply_apply,id_eq,Matrix.fromCols_apply_inl]
    exact contDiff_const
  | inr j =>
    simpa only [materialGraphPlane, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq,
      Matrix.fromCols_apply_inr, Matrix.of_apply, Function.comp_def] using!
      (contDiff_pi.mp (contDiff_pi.mp
        (contDiff_id : ContDiff ℂ ∞ (id : (Fin a → Fin d → ℂ) → (Fin a → Fin d → ℂ))) s) j)

theorem contDiff_complexSparseRows (star : Fin v → Finset (Fin v))
    (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    ContDiff ℂ ∞ (fun (u : SparseWitnessCoordinates ℂ star i z) b j => sparseWitnessRows star i z u b j) := by
  apply contDiff_pi.mpr
  intro b
  apply contDiff_pi.mpr
  intro j
  by_cases hs : j ∈ star (i b)
  · let t : SparsePivotSlots star i := ⟨b,⟨j,hs⟩⟩
    simp only [sparseWitnessRows, dif_pos hs]
    change ContDiff ℂ ∞ (fun u : SparseWitnessCoordinates ℂ star i z => sparsePivotRead star i z u t)
    by_cases ht : t = z
    · simp only [sparsePivotRead,dif_pos ht]
      exact contDiff_const
    · simp only [sparsePivotRead,dif_neg ht]
      exact contDiff_apply ℂ (fun _ : {w : SparsePivotSlots star i // w ≠ z} => ℂ) ⟨t,ht⟩
  · simp only [sparseWitnessRows,dif_neg hs]
    exact contDiff_const

theorem contDiff_complexTranspose {X u w : Type*} [Fintype u] [Fintype w]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (A : X → Matrix u w ℂ) (h : ContDiff ℂ ∞ (fun x i j => A x i j)) :
    ContDiff ℂ ∞ (fun x i j => (A x).transpose i j) :=
  contDiff_pi.mpr fun j => contDiff_pi.mpr fun l => contDiff_pi.mp (contDiff_pi.mp h l) j

/-- All material-graph, projective sparse and kernel-graph coefficients
can vary simultaneously. This polynomial extends to the full marked
space, including invalid pivot arrays outside the needed incidence. -/
theorem contDiff_complexNineNormal (idx : I × Fin n ≃ Fin p) (ord : Fin v ≃ O) (C : Matrix O I ℂ)
    (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n) (f : (Fin 9 ⊕ Fin (r-9)) ≃ Fin r)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i) :
    ContDiff ℂ ∞ (fun x : ComplexNineMarks n a star i z × (Fin p → ℂ) =>
      complexNineNormal idx ord C e f star i z x.1 x.2) := by
  let X := ComplexNineMarks n a star i z × (Fin p → ℂ)
  let L := (complexRowsInOrder ord).comp ((mulComplexLeft C).comp (unpackComplexRows idx))
  have h₁ : ContDiff ℂ ∞ (fun (x : X) j l => materialGraphPlane e x.1.1 j l) :=
    (contDiff_complexGraph e).comp (contDiff_fst.comp contDiff_fst)
  have h₂ : ContDiff ℂ ∞ (fun (x : X) j l => (sparseWitnessRows star i z x.1.2.1).transpose j l) :=
    contDiff_complexTranspose _ ((contDiff_complexSparseRows star i z).comp
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
  have h₃ : ContDiff ℂ ∞ (fun (x : X) j l => (materialGraphPlane f x.1.2.2).transpose j l) :=
    contDiff_complexTranspose _ ((contDiff_complexGraph f).comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  exact contDiff_complexProduct _ _ (contDiff_complexProduct _ _
    (contDiff_complexProduct _ _ h₁ (L.contDiff.comp contDiff_snd)) h₂) h₃

end Normal

section NormalRank

variable {n a v r p : ℕ} {O A B L R U J : Type*} [Fintype O] [Fintype A] [Fintype B] [Fintype J]
  [Fintype L] [Fintype R] [Fintype U]

/-- The same real register tuple gives 9a complex normal directions at
each material plane and actual sparse pivot. The last graph is arbitrary,
including the one obtained from the original Gram-zero sample. -/
theorem registeredComplexNineNormal_surjective
    (idx : RegisteredInputs L R U J × Fin n ≃ Fin p) (ord : Fin v ≃ RegisteredNames O A B J)
    (e : (Fin a ⊕ Fin (n-a)) ≃ Fin n) (f : (Fin 9 ⊕ Fin (r-9)) ≃ Fin r)
    (star : Fin v → Finset (Fin v)) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (m : ComplexNineMarks n a star i z)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (oU : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (hp : ((sparseWitnessRows star i z m.2.1).submatrix id i).det ≠ 0)
    (ho : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (oU.submatrix (fun j : {j : O // Sum.inl j ∈ S} => j.val) id).rank =
            Fintype.card {j : O // Sum.inl j ∈ S})
    (hl : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (left.submatrix (fun j : {j : A // Sum.inr (Sum.inl j) ∈ S} => j.val) id).rank =
            Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S})
    (hr : let S := (Finset.univ.biUnion fun q => star (i q)).map ord.toEmbedding
          (right.submatrix (fun j : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => j.val) id).rank =
            Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S}) :
    let φ := algebraMap ℝ ℂ
    let C := registerCoefficientMatrix (J := J) (oL.map φ) (oR.map φ) (oU.map φ) (left.map φ) (right.map φ)
    Function.Surjective (complexNineNormal idx ord C e f star i z m) := by
  intro φ C W
  obtain ⟨Y,hY⟩ := graphKernelNormal_surjective f m.2.2 W
  obtain ⟨V,hV⟩ := registeredComplexGraphEffective_surjective e m.1 star i z m.2.1 ord
    oL oR oU left right hp ho hl hr Y
  let t := fun j : Fin p => V (idx.symm j).1 (idx.symm j).2
  refine ⟨t,?_⟩
  rw [complexNineNormal_apply]
  have hh : (Matrix.of fun j b => t (idx (j,b))) = Matrix.of V := by
    ext j b
    simp [t]
  rw [hh]
  dsimp only [C]
  rw [registerCoefficientMatrix_mul]
  exact (congrArg (fun M : Matrix (Fin a) (Fin r) ℂ => M * (materialGraphPlane f m.2.2).transpose) hV).trans hY

end NormalRank

section AllPlanes

variable {p q n a v : ℕ} {O A B L R U J X : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The complex matrix of material columns evaluated at the original
real raw jet parameters and the one fixed real numerical tuple. -/
def complexRegisteredMaterialColumns
    (idx : RegisteredInputs L R U J × Fin n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (old : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ) (x : Fin q → ℝ) : Matrix (Fin n) (Fin v) ℂ :=
  let φ := algebraMap ℝ ℂ
  let C := registerCoefficientMatrix (J := J) (oL.map φ) (oR.map φ) (old.map φ) (left.map φ) (right.map φ)
  let P := Matrix.of fun j b => realCoefficientSlice q x (idx (j,b))
  (C*P).transpose.submatrix id ord

private theorem complexLinearFamily_projection_null
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedSpace ℂ M]
    [IsScalarTower ℝ ℂ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [FiniteDimensional ℂ F]
    (W : Set ((Fin p → ℝ) × X)) (hW : IsOpen W)
    (raw : (Fin p → ℝ) × X → Fin q → ℝ) (hs : ContDiffOn ℝ ∞ raw W)
    (hsub : ∀ w ∈ W, Function.Surjective (fderiv ℝ (fun t => raw (t,w.2)) w.1))
    (G : M → (Fin q → ℂ) →L[ℂ] F)
    (hG : ContDiff ℂ ∞ (fun z : M × (Fin q → ℂ) => G z.1 z.2))
    (R : Set ((Fin p → ℝ) × (X × M)))
    (hR : ∀ y ∈ R, (y.1,y.2.1) ∈ W ∧ G y.2.2 (realCoefficientSlice q (raw (y.1,y.2.1))) = 0)
    (honto : ∀ y ∈ R, Function.Surjective (G y.2.2))
    (hdim : Module.finrank ℝ (X × M) < Module.finrank ℂ F) :
    volume (Prod.fst '' R) = 0 := by
  let Z := (Fin p → ℝ) × (X × M)
  let π := fun y : Z => (y.1,y.2.1)
  let V := π ⁻¹' W
  let m := fun y : Z => y.2.2
  let g := fun z : M × (Fin q → ℂ) => G z.1 z.2
  have hπ : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hr : ContDiffOn ℝ ∞ (raw ∘ π) V :=
    hs.comp hπ.contDiffOn (show MapsTo π V W from fun _ hy => hy)
  have hm : ContDiff ℝ ∞ m := contDiff_snd.comp contDiff_snd
  have hc : ContDiffOn ℝ ∞ ((realCoefficientSlice q) ∘ (raw ∘ π)) V :=
    (realCoefficientSlice q).contDiff.comp_contDiffOn hr
  let pair := fun y : Z => (m y, realCoefficientSlice q (raw (π y)))
  have hpair : ContDiffOn ℝ ∞ pair V := hm.contDiffOn.prodMk hc
  have hreal : ContDiff ℝ ∞ g := hG.restrict_scalars ℝ
  have hread : ContDiffOn ℝ ∞ (g ∘ pair) V := hreal.comp_contDiffOn hpair
  apply complexMarked_realParameter_projection_null (F := F) V (hW.preimage hπ.continuous)
    (raw ∘ π) hr (fun z : X × M => (G z.2 : (Fin q → ℂ) → F)) hread R hR
  · exact fun y hy => hsub (π y) (hR y hy).1
  · exact fun y _ => (G y.2.2).differentiableAt
  · intro y hy
    rw [(G y.2.2).fderiv, LinearMap.range_eq_top.mpr (honto y hy), finrank_top]
    exact hdim

private theorem complexNineMarks_dimension {r : ℕ}
    (C₀ : ℕ) (hn : (nineGraph_realBudget C₀).choose ≤ n) (ha : a ≤ n) (ha' : n-2 ≤ a)
    (Δ : ℕ) (hΔ : Δ ≤ C₀*(Nat.sqrt n+1)) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (i : Fin r ↪ Fin v) (z : SparsePivotSlots star i)
    (hr : r ≤ 10000) (hX : Module.finrank ℝ X ≤ n+n/20+C₀*(Nat.sqrt n+1)) :
    Module.finrank ℝ (X × ComplexNineMarks n a star i z) < Module.finrank ℂ (Fin a → Fin 9 → ℂ) := by
  have hmark := complexPlaneWitness_realDimension (a := a) (d := n-a) star i z Δ hdegree
  have matdim (u v : ℕ) : Module.finrank ℂ (Fin u → Fin v → ℂ) = u*v := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  have hker : Module.finrank ℝ (Fin 9 → Fin (r-9) → ℂ) = 2*(9*(r-9)) := by
    rw [finrank_real_of_complex, matdim]
  have hfee := (nineGraph_realBudget C₀).choose_spec n hn a ha ha' Δ hΔ r hr
  unfold ComplexNineMarks
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, hker, matdim]
  rw [Module.finrank_prod] at hmark
  omega

/-- For one real raw family, eliminate the simultaneous choice of all
complex material planes and all homogeneous sparse witnesses of bounded
formal ranks 17..10000. No complex-to-real dimension doubling of the
normal is used. All real and complex marks are charged explicitly. -/
theorem allComplexPlanes_boundedSparse_projection_null
    (C₀ : ℕ) (hn : (nineGraph_realBudget C₀).choose ≤ n) (ha : a ≤ n) (ha' : n-2 ≤ a)
    (Δ : ℕ) (hΔ : Δ ≤ C₀*(Nat.sqrt n+1)) (star : Fin v → Finset (Fin v))
    (hdegree : ∀ j, (star j).card ≤ Δ+1)
    (idx : RegisteredInputs L R U J × Fin n ≃ Fin q) (ord : Fin v ≃ RegisteredNames O A B J)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (old : Matrix O U ℝ)
    (left : Matrix A L ℝ) (right : Matrix B R ℝ)
    (hranks : ∀ S : Finset (RegisteredNames O A B J), S.card ≤ 10000*(Δ+1) →
      (old.submatrix (fun j : {j : O // Sum.inl j ∈ S} => j.val) id).rank = Fintype.card {j : O // Sum.inl j ∈ S} ∧
      (left.submatrix (fun j : {j : A // Sum.inr (Sum.inl j) ∈ S} => j.val) id).rank =
        Fintype.card {j : A // Sum.inr (Sum.inl j) ∈ S} ∧
      (right.submatrix (fun j : {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S} => j.val) id).rank =
        Fintype.card {j : B // Sum.inr (Sum.inr (Sum.inl j)) ∈ S})
    (W : Set ((Fin p → ℝ) × X)) (hW : IsOpen W)
    (raw : (Fin p → ℝ) × X → Fin q → ℝ) (hs : ContDiffOn ℝ ∞ raw W)
    (hsub : ∀ z ∈ W, Function.Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1))
    (hX : Module.finrank ℝ X ≤ n+n/20+C₀*(Nat.sqrt n+1)) :
    let P := fun z => complexRegisteredMaterialColumns idx ord oL oR old left right (raw z)
    volume (Prod.fst '' {z ∈ W | ∃ H : Matrix (Fin a) (Fin n) ℂ, H.rank = a ∧
      ∃ D : Matrix (Fin v) (Fin v) ℂ, D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧
        17 ≤ D.rank ∧ D.rank ≤ 10000 ∧ (H*P z)*D*(H*P z).transpose = 0}) = 0 := by
  classical
  intro P
  let φ := algebraMap ℝ ℂ
  let C := registerCoefficientMatrix (J := J) (oL.map φ) (oR.map φ) (old.map φ) (left.map φ) (right.map φ)
  let T := {r : Fin 10001 // 17 ≤ r.val}
  let bad (r : T) (s : Fin a ↪ Fin n) (i : Fin r.val.val ↪ Fin v) (z : SparsePivotSlots star i)
      (j : Fin 9 ↪ Fin r.val.val) : Set ((Fin p → ℝ) × (X × ComplexNineMarks n a star i z)) :=
    {y | (y.1,y.2.1) ∈ W ∧ ((sparseWitnessRows star i z y.2.2.2.1).submatrix id i).det ≠ 0 ∧
      complexNineNormal idx ord C (completeFirstPivot s).choose (completeFirstPivot j).choose star i z
        y.2.2 (realCoefficientSlice q (raw (y.1,y.2.1))) = 0}
  have hnull (r : T) (s : Fin a ↪ Fin n) (i : Fin r.val.val ↪ Fin v) (z : SparsePivotSlots star i)
      (j : Fin 9 ↪ Fin r.val.val) : volume (Prod.fst '' bad r s i z j) = 0 := by
    let r₀ := r.val.val
    have hr : r₀ ≤ 10000 := by have := r.val.isLt; dsimp [r₀]; omega
    let e := (completeFirstPivot s).choose
    let f := (completeFirstPivot j).choose
    let G := complexNineNormal idx ord C e f star i z
    have hG : ContDiff ℂ ∞ (fun w : ComplexNineMarks n a star i z × (Fin q → ℂ) => G w.1 w.2) :=
      contDiff_complexNineNormal idx ord C e f star i z
    apply complexLinearFamily_projection_null W hW raw hs hsub G hG (bad r s i z j)
    · exact fun _ hy => ⟨hy.1,hy.2.2⟩
    · intro y hy
      have hsize := (sparseStarUnion_card star i ord Δ hdegree).trans (Nat.mul_le_mul_right (Δ+1) hr)
      obtain ⟨ho,hl,hrg⟩ := hranks _ hsize
      exact registeredComplexNineNormal_surjective idx ord e f star i z y.2.2
        oL oR old left right hy.2.1 ho hl hrg
    · exact complexNineMarks_dimension C₀ hn ha ha' Δ hΔ star hdegree i z hr hX
  apply measure_mono_null (t := ⋃ (r : T) (s : Fin a ↪ Fin n) (i : Fin r.val.val ↪ Fin v)
    (z : SparsePivotSlots star i) (j : Fin 9 ↪ Fin r.val.val), Prod.fst '' bad r s i z j)
  · rintro _ ⟨w,⟨hw,H,hH,D,hsD,hnD,hsupp,h₁₇,hlarge,hzero⟩,rfl⟩
    let r : T := ⟨⟨D.rank,by omega⟩,h₁₇⟩
    obtain ⟨s,T₀,hB,he⟩ := exists_materialGraphPlane H hH
    let H₀ := materialGraphPlane (completeFirstPivot s).choose T₀
    have hzero' : (H₀*P w)*D*(H₀*P w).transpose = 0 := by
      apply (replaceMaterialPlaneInGram _ hB H₀ (P w) D).mp
      rw [← he]
      exact hzero
    obtain ⟨i,z,u,_,_,_,_,hp,_,hF,hgram,_⟩ :=
      sparseGramWitnessAndFrame star D hsD hnD hsupp Δ hdegree (H₀*P w) hzero'
    obtain ⟨j,T₁,hN⟩ := nineGraphOfIsotropicSample _ hF _ hgram h₁₇
    refine mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨z,mem_iUnion.mpr
      ⟨j,(w.1,w.2,T₀,u,T₁),⟨hw,hp,?_⟩,rfl⟩⟩⟩⟩⟩
    exact hN
  · exact measure_iUnion_null fun r => measure_iUnion_null fun s => measure_iUnion_null fun i =>
      measure_iUnion_null fun z => measure_iUnion_null (hnull r s i z)

end AllPlanes

section Affine

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {I₀ : Type*} [Fintype I₀] {q n : ℕ}

def flattenRealMaterialColumns (idx : I₀ × Fin n ≃ Fin q) : (I₀ → Fin n → ℝ) →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun t =>
    (ContinuousLinearMap.proj (idx.symm t).2 : (Fin n → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (idx.symm t).1)

theorem flattenRealMaterialColumns_surjective (idx : I₀ × Fin n ≃ Fin q) :
    Function.Surjective (flattenRealMaterialColumns idx) := by
  intro x
  refine ⟨fun j t => x (idx (j,t)),?_⟩
  funext t
  change x (idx ((idx.symm t).1,(idx.symm t).2)) = x t
  rw [Prod.eta,idx.apply_symm_apply]

variable {E H M N O A B L R U J : Type*} {p a v : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [Fintype N] [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R] [Fintype U] [Fintype J]

/-- A single real numerical tuple is elected before all moving planes.
The original real affine global parameter then avoids every complex
plane of the tested dimension at every material point of this chart,
and every nonzero complex sparse witness with rank 17..10000. -/
theorem electAffine_allComplexPlanes_boundedSparse
    (C : ℕ) (hn : max (nineGraph_realBudget C).choose (absoluteSmallPivotRegisterCapacity C).choose ≤ n)
    (h₀ : n/20-2*((n/20)/5) ≤ Fintype.card U)
    (h₁ : (n/20)/5 ≤ Fintype.card L) (h₂ : (n/20)/5 ≤ Fintype.card R)
    (window : Set (RegisterCells O U A L B R → ℝ)) (hwin : IsOpen window) (hne : window.Nonempty) :
    ∃ w ∈ window, ∀ Δ ≤ C*(Nat.sqrt n+1), ∀ (star : Fin v → Finset (Fin v)),
      (∀ j, (star j).card ≤ Δ+1) → a ≤ n → n-2 ≤ a →
      ∀ (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
        (f₀ : N → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) →
      ∀ (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ N) (c : M)
        (ord : Fin v ≃ RegisteredNames O A B J) (idx : RegisteredInputs L R U J × Fin n ≃ Fin q)
        (oL : Matrix O L ℝ) (oR : Matrix O R ℝ),
        let raw := affineRestrictedElementaryReadings atlas f₀ b names (Equiv.refl (Fin n)).toEmbedding c
        let P := fun z : (Fin p → ℝ) × E => complexRegisteredMaterialColumns idx ord oL oR
          (fun t u => w (.inl (t,u))) (fun t u => w (.inr (.inl (t,u)))) (fun t u => w (.inr (.inr (t,u))))
          (flattenRealMaterialColumns idx (raw (coords z.1,z.2)))
        volume (Prod.fst '' {z ∈ univ ×ˢ (extChartAt I c).target |
          ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ D : Matrix (Fin v) (Fin v) ℂ,
            D.IsSymm ∧ D ≠ 0 ∧ (∀ i j, j ∉ star i → D i j = 0) ∧ 17 ≤ D.rank ∧ D.rank ≤ 10000 ∧
            (H₀*P z)*D*(H₀*P z).transpose = 0}) = 0 := by
  classical
  let K := 10000*(C*(Nat.sqrt n+1)+1)
  have hcap := (absoluteSmallPivotRegisterCapacity C).choose_spec n ((le_max_right _ _).trans hn) _ le_rfl
  obtain ⟨w,hw,hall⟩ := electEverySmallRegisterSublist (J := J) K
    ((hcap.trans (min_le_right _ _)).trans h₀) ((hcap.trans (min_le_left _ _)).trans h₁)
    ((hcap.trans (min_le_left _ _)).trans h₂) window hwin hne
  refine ⟨w,hw,?_⟩
  intro Δ hΔ star hstar ha ha' atlas coords f₀ hf b names c ord idx oL oR
  let plane := (Equiv.refl (Fin n)).toEmbedding
  let read := affineRestrictedElementaryReadings atlas f₀ b names plane c
  let π := fun z : (Fin p → ℝ) × E => (coords z.1,z.2)
  let L₀ := flattenRealMaterialColumns idx
  let raw := fun z : (Fin p → ℝ) × E => L₀ (read (π z))
  let W := (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target
  have hW : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)
  have h := affineRestrictedElementaryReadings_regular atlas f₀ hf b names plane c
  have hπ : ContDiff ℝ ∞ π := (coords.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hs : ContDiffOn ℝ ∞ raw W :=
    L₀.contDiff.comp_contDiffOn (h.1.comp hπ.contDiffOn (fun _ hz => ⟨mem_univ _,hz.2⟩))
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  apply allComplexPlanes_boundedSparse_projection_null C ((le_max_left _ _).trans hn) ha ha' Δ hΔ
    star hstar idx ord oL oR _ _ _ _ W hW raw hs _ (by rw [hE]; omega)
  · intro S hS
    exact hall S (hS.trans (Nat.mul_le_mul_left 10000 (Nat.succ_le_succ hΔ)))
  · intro z hz
    have hd := (h.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds
      (show π z ∈ univ ×ˢ (extChartAt I c).target from ⟨mem_univ _,hz.2⟩))).differentiableAt (by simp)
    have hfix := (hasFDerivAt_prodMk_left (𝕜 := ℝ) (coords z.1) z.2).differentiableAt
    have hf₀ : DifferentiableAt ℝ (fun t => read (t,z.2)) (coords z.1) :=
      DifferentiableAt.comp (g := read) (f := fun t => (t,z.2)) (coords z.1) hd hfix
    have hc := ((L₀.hasFDerivAt.comp _ hf₀.hasFDerivAt).comp z.1 coords.toContinuousLinearMap.hasFDerivAt).fderiv
    change Function.Surjective (fderiv ℝ (((fun u => L₀ u) ∘ fun t => read (t,z.2)) ∘ fun t => coords t) z.1)
    rw [hc]
    exact ((flattenRealMaterialColumns_surjective idx).comp (h.2 (coords z.1) z.2 hz.2)).comp coords.surjective

end Affine

end CriticalEmbedding.Coefficients
