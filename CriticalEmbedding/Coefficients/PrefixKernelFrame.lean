import CriticalEmbedding.Coefficients.SparseGramWitness
import CriticalEmbedding.Coefficients.PencilStallStrata
import CriticalEmbedding.Coefficients.MaterialRawScores
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# A prefix-determined frame in the score kernel

After a pivot choice in the prefix score table, its kernel has polynomial
columns with top block `-adj(A) B` and free block `det(A) I`. The free
coordinates certify independence, and the prefix rank gives the full
kernel. These columns and their derivatives only see the prefix data.
At a genuine stall the appended square vanishes on every selected column.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Matrix Set Continuation
open scoped BigOperators Classical ContDiff Topology

section Algebra

variable {K : Type*} [Field K] {N h r d k : ℕ}

def prefixPivotColumns (e : (Fin r ⊕ Fin d) ≃ Fin N) : Fin r ↪ Fin N :=
  Function.Embedding.inl.trans e.toEmbedding

def prefixPivot (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (P : Matrix (Fin h) (Fin N) K) : Matrix (Fin r) (Fin r) K :=
  P.submatrix i (prefixPivotColumns e)

def prefixFreeBlock (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (P : Matrix (Fin h) (Fin N) K) : Matrix (Fin r) (Fin d) K :=
  P.submatrix i (e ∘ Sum.inr)

/-- The k selected coefficients of the kernel frame, in the original
stress coordinates. This formula extends polynomially across singular
minors. Its full kernel interpretation holds on the attained rank. -/
def prefixKernelFrame (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K) : Matrix (Fin N) (Fin k) K :=
  let A := prefixPivot i e P
  let B := prefixFreeBlock i e P
  (Matrix.fromRows (-(A.adjugate*B)) (A.det • (1 : Matrix (Fin d) (Fin d) K))).submatrix e.symm w

theorem prefixKernelFrame_at_pivot (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K) (u : Fin r) (b : Fin k) :
    prefixKernelFrame i e w P (e (.inl u)) b =
      -((prefixPivot i e P).adjugate * prefixFreeBlock i e P) u (w b) := by
  simp [prefixKernelFrame]

theorem prefixKernelFrame_at_free (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K) (u : Fin d) (b : Fin k) :
    prefixKernelFrame i e w P (e (.inr u)) b =
      if u = w b then (prefixPivot i e P).det else 0 := by
  by_cases h : u = w b <;> simp [prefixKernelFrame,Matrix.one_apply,h,smul_eq_mul]

/-- The selected pivot rows kill the extended columns everywhere,
including at a degenerate pivot. -/
theorem prefixPivotRows_killFrame (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K) :
    P.submatrix i id * prefixKernelFrame i e w P = 0 := by
  let A := prefixPivot i e P
  let B := prefixFreeBlock i e P
  let G := Matrix.fromRows (-(A.adjugate*B)) (A.det • (1 : Matrix (Fin d) (Fin d) K))
  have hrows : (P.submatrix i id).submatrix id e = Matrix.fromCols A B := by
    ext a b
    cases b <;> rfl
  have hG : (prefixKernelFrame i e w P).submatrix e id = G.submatrix id w := by
    ext a b
    change G (e.symm (e a)) (w b) = G a (w b)
    rw [e.symm_apply_apply]
  have hcancel : Matrix.fromCols A B * G = 0 := by
    rw [show G = Matrix.fromRows (-(A.adjugate*B)) (A.det • (1 : Matrix (Fin d) (Fin d) K)) from rfl,
      Matrix.fromCols_mul_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, neg_add_cancel]
  calc
    _ = (P.submatrix i id).submatrix id e * (prefixKernelFrame i e w P).submatrix e id := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    _ = Matrix.fromCols A B * G.submatrix id w := by rw [hrows,hG]
    _ = (Matrix.fromCols A B * G).submatrix id w := by
      have he : (⇑(Equiv.refl (Fin r ⊕ Fin d)) : _ → _) = id := rfl
      simpa only [he,Matrix.submatrix_id_id] using
        (Matrix.submatrix_mul_equiv (Matrix.fromCols A B) G id
          (Equiv.refl (Fin r ⊕ Fin d)) w)
    _ = 0 := by rw [hcancel]; rfl

/-- Every prefix row kills the frame on the attained rank. -/
theorem prefixKernelFrame_in_kernel (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K)
    (hp : (prefixPivot i e P).det ≠ 0) (hr : P.rank ≤ r) :
    P * prefixKernelFrame i e w P = 0 := by
  let j := prefixPivotColumns e
  let F := prefixKernelFrame i e w P
  have h := reconstructRectangularAtPivot P i j hp hr
  calc
    P * F = (P.submatrix id j * ((P.submatrix i j)⁻¹ * P.submatrix i id)) * F :=
      congrArg (fun X => X * F) h
    _ = 0 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, prefixPivotRows_killFrame, Matrix.mul_zero,
      Matrix.mul_zero]

theorem prefixKernelFrame_readFree (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K) (t : Fin k → K) (b : Fin k) :
    (prefixKernelFrame i e w P).mulVec t (e (.inr (w b))) = (prefixPivot i e P).det * t b := by
  simp only [Matrix.mulVec, dotProduct, prefixKernelFrame_at_free, w.injective.eq_iff]
  rw [Finset.sum_eq_single b]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- Linear independence is witnessed by explicitly reading the free
slots, without choosing a basis in a variable kernel. -/
theorem prefixKernelFrame_injective (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) (P : Matrix (Fin h) (Fin N) K)
    (hp : (prefixPivot i e P).det ≠ 0) :
    Function.Injective (prefixKernelFrame i e w P).mulVec := by
  intro x y h
  funext b
  have hb := congrFun h (e (.inr (w b)))
  rw [prefixKernelFrame_readFree, prefixKernelFrame_readFree] at hb
  exact mul_left_cancel₀ hp hb

/-- For all complementary columns the image equals the whole prefix
kernel. Valid on the pointwise rank stratum even if the rank changes
arbitrarily close to this point. -/
theorem prefixKernelFrame_range (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (P : Matrix (Fin h) (Fin N) K) (hp : (prefixPivot i e P).det ≠ 0) (hr : P.rank = r) :
    LinearMap.range (prefixKernelFrame i e (Equiv.refl (Fin d)).toEmbedding P).mulVecLin = P.mulVecLin.ker := by
  let w := (Equiv.refl (Fin d)).toEmbedding
  let G := prefixKernelFrame i e w P
  have hzero := prefixKernelFrame_in_kernel i e w P hp hr.le
  have hle : LinearMap.range G.mulVecLin ≤ P.mulVecLin.ker := by
    rintro _ ⟨t,rfl⟩
    change P.mulVec (G.mulVec t) = 0
    rw [Matrix.mulVec_mulVec,hzero,Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_le hle
  have hsum : r+d=N := by simpa using Fintype.card_congr e
  have hnull := P.mulVecLin.finrank_range_add_finrank_ker
  change P.rank + Module.finrank K P.mulVecLin.ker = _ at hnull
  rw [hr,Module.finrank_fin_fun] at hnull
  have him : Module.finrank K (LinearMap.range G.mulVecLin) = d := by
    rw [LinearMap.finrank_range_of_inj (prefixKernelFrame_injective i e w P hp),Module.finrank_fin_fun]
  omega

/-- A genuine non-increase of row rank forces the new row to vanish
on the existing full kernel. -/
theorem equal_appendRank_kills_kernel (P : Matrix (Fin h) (Fin N) K) (row : Fin N → K)
    (hstall : (Matrix.fromRows P (Matrix.of fun _ : Unit => row)).rank = P.rank)
    (v : Fin N → K) (hv : P.mulVec v = 0) : dotProduct row v = 0 := by
  classical
  let S := Matrix.fromRows P (Matrix.of fun _ : Unit => row)
  have hle : Submodule.span K (Set.range P.row) ≤ Submodule.span K (Set.range S.row) :=
    Submodule.span_mono fun _ ⟨j,hj⟩ => ⟨Sum.inl j,hj⟩
  have heq : Submodule.span K (Set.range P.row) = Submodule.span K (Set.range S.row) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [← S.rank_eq_finrank_span_row, ← P.rank_eq_finrank_span_row]
    exact hstall.le
  have hrow : row ∈ Submodule.span K (Set.range P.row) :=
    heq.ge (Submodule.subset_span ⟨Sum.inr (),rfl⟩)
  let L : (Fin N → K) →ₗ[K] K := ∑ j, v j • LinearMap.proj j
  have hL (y : Fin N → K) : L y = dotProduct y v := by
    simp [L, dotProduct, smul_eq_mul, mul_comm]
  have hkill : Submodule.span K (Set.range P.row) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change L (P.row j) = 0
    exact (hL _).trans (congrFun hv j)
  exact (hL row).symm.trans (hkill hrow)

end Algebra

section ChartMenu

variable {h N k r d : ℕ}

theorem contDiff_prefixKernelFrame (i : Fin r ↪ Fin h) (e : (Fin r ⊕ Fin d) ≃ Fin N)
    (w : Fin k ↪ Fin d) :
    ContDiff ℝ ∞ (fun P : RectBlock h N => (fun a b => prefixKernelFrame i e w (Matrix.of P) a b :
      RectBlock N k)) := by
  let A := fun P : RectBlock h N => prefixPivot i e (Matrix.of P)
  let B := fun P : RectBlock h N => prefixFreeBlock i e (Matrix.of P)
  have hA (a b : Fin r) : ContDiff ℝ ∞ (fun P => A P a b) :=
    (contDiff_apply ℝ (fun _ : Fin N => ℝ) (e (.inl b))).comp
      (contDiff_apply ℝ (fun _ : Fin h => Fin N → ℝ) (i a))
  have hB (a : Fin r) (b : Fin d) : ContDiff ℝ ∞ (fun P => B P a b) :=
    (contDiff_apply ℝ (fun _ : Fin N => ℝ) (e (.inr b))).comp
      (contDiff_apply ℝ (fun _ : Fin h => Fin N → ℝ) (i a))
  have hdet := smoothEntryDet A hA
  have hadj (a b : Fin r) : ContDiff ℝ ∞ (fun P => (A P).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply]
    apply smoothEntryDet
    intro u l
    by_cases hz : u = b
    · subst u
      simp only [Matrix.updateRow_self]
      exact contDiff_const
    · simpa only [Matrix.updateRow_ne hz] using hA u l
  apply contDiff_pi.mpr
  intro a
  obtain ⟨t,rfl⟩ := e.surjective a
  apply contDiff_pi.mpr
  intro b
  cases t with
  | inl l =>
    simp_rw [prefixKernelFrame_at_pivot, Matrix.mul_apply]
    exact (ContDiff.sum (fun q _ => (hadj l q).mul (hB q (w b)))).neg
  | inr l =>
    simp_rw [prefixKernelFrame_at_free]
    by_cases hz : l = w b
    · simpa only [if_pos hz] using hdet
    · simp only [if_neg hz]
      exact contDiff_const

/-- Finite menu of prefix ranks and nonzero row/column minors which
leave at least k coordinates free. -/
abbrev PrefixKernelChart (h N k : ℕ) :=
  {s : (r : Fin (N+1)) × ((Fin r.val ↪ Fin h) × (Fin r.val ↪ Fin N)) // k ≤ N-s.1.val}

def prefixChartMinor (z : PrefixKernelChart h N k) (P : RectBlock h N) :
    Matrix (Fin z.val.1.val) (Fin z.val.1.val) ℝ :=
  (Matrix.of P).submatrix z.val.2.1 z.val.2.2

def prefixChartFrame (z : PrefixKernelChart h N k) (P : RectBlock h N) : Matrix (Fin N) (Fin k) ℝ :=
  prefixKernelFrame z.val.2.1 (completeFirstPivot z.val.2.2).choose
    (Fin.castLEEmb z.property) (Matrix.of P)

theorem prefixChartMinor_eq (z : PrefixKernelChart h N k) (P : RectBlock h N) :
    prefixPivot z.val.2.1 (completeFirstPivot z.val.2.2).choose (Matrix.of P) = prefixChartMinor z P := by
  ext a b
  change P (z.val.2.1 a) ((completeFirstPivot z.val.2.2).choose (.inl b)) = P (z.val.2.1 a) (z.val.2.2 b)
  rw [(completeFirstPivot z.val.2.2).choose_spec]

theorem contDiff_prefixChartFrame (z : PrefixKernelChart h N k) :
    ContDiff ℝ ∞ (fun P : RectBlock h N => (fun a b => prefixChartFrame z P a b : RectBlock N k)) :=
  contDiff_prefixKernelFrame _ _ _

theorem isOpen_prefixMinor (z : PrefixKernelChart h N k) :
    IsOpen {P : RectBlock h N | (prefixChartMinor z P).det ≠ 0} :=
  isOpen_ne_fun
    ((continuous_id.matrix_submatrix (z.val.2.1 : Fin z.val.1.val → Fin h)
      (z.val.2.2 : Fin z.val.1.val → Fin N)).matrix_det) continuous_const

/-- The finite menu covers every prefix having enough true kernel
dimension. It chooses the actual rank and a minor before a new first
or any information about its square is supplied. -/
theorem exists_attainedPrefixKernelChart (P : RectBlock h N)
    (hk : k ≤ Module.finrank ℝ (Matrix.of P).mulVecLin.ker) :
    ∃ z : PrefixKernelChart h N k, (Matrix.of P).rank = z.val.1.val ∧
      (prefixChartMinor z P).det ≠ 0 := by
  let A := Matrix.of P
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℝ A.mulVecLin.ker = _ at h
  rw [Module.finrank_fin_fun] at h
  let r : Fin (N+1) := ⟨A.rank,by omega⟩
  obtain ⟨i,j,hp⟩ := existsInvertibleRectangularPivot A
  refine ⟨⟨⟨r,(i,j)⟩,?_⟩,rfl,hp⟩
  change k ≤ N-A.rank
  change k ≤ Module.finrank ℝ A.mulVecLin.ker at hk
  omega

theorem prefixChartFrame_mem_kernel (z : PrefixKernelChart h N k) (P : RectBlock h N)
    (hp : (prefixChartMinor z P).det ≠ 0) (hr : (Matrix.of P).rank ≤ z.val.1.val) :
    Matrix.of P * prefixChartFrame z P = 0 :=
  prefixKernelFrame_in_kernel _ _ _ _ ((prefixChartMinor_eq z P).symm ▸ hp) hr

theorem prefixChartFrame_injective (z : PrefixKernelChart h N k) (P : RectBlock h N)
    (hp : (prefixChartMinor z P).det ≠ 0) :
    Function.Injective (prefixChartFrame z P).mulVec :=
  prefixKernelFrame_injective _ _ _ _ ((prefixChartMinor_eq z P).symm ▸ hp)

end ChartMenu

section ActualStress

variable {h n k : ℕ}

/-- The real symmetric pencil in the same material coordinates as the
genuine square rows. Its only variable input is the prefix table. -/
def prefixMaterialPencil (z : PrefixKernelChart h ((n+1).choose 2) k)
    (P : RectBlock h ((n+1).choose 2)) (b : Fin k) : RectBlock n n :=
  materialStressEntries n ((prefixChartFrame z P).col b)

theorem prefixMaterialPencil_symm (z : PrefixKernelChart h ((n+1).choose 2) k)
    (P : RectBlock h ((n+1).choose 2)) (b : Fin k) :
    (Matrix.of (prefixMaterialPencil z P b)).IsSymm :=
  symPivot_symm (fun j => (prefixChartFrame z P).col b (stressCoordinateIndex n j))

theorem contDiff_prefixMaterialPencil (z : PrefixKernelChart h ((n+1).choose 2) k) :
    ContDiff ℝ ∞ (prefixMaterialPencil z) := by
  apply contDiff_pi.mpr
  intro b
  apply (materialStressEntries n).contDiff.comp
  apply contDiff_pi.mpr
  intro j
  exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_prefixChartFrame z) j) b)

theorem prefixMaterialPencil_member (z : PrefixKernelChart h ((n+1).choose 2) k)
    (P : RectBlock h ((n+1).choose 2)) (t : Fin k → ℝ) :
    ∑ b, t b • Matrix.of (prefixMaterialPencil z P b) =
      Matrix.of (materialStressEntries n ((prefixChartFrame z P).mulVec t)) := by
  let G := prefixChartFrame z P
  have he : (∑ b, t b • G.col b) = G.mulVec t := by
    funext a
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  change (∑ b, t b • materialStressEntries n (G.col b)) = materialStressEntries n (G.mulVec t)
  rw [← he,map_sum]
  simp only [map_smul]

/-- A true rank stall in the appended square produces the k homogeneous
equations of this particular frame, in the true real symmetric forms. -/
theorem prefixMaterialPencil_stall (z : PrefixKernelChart h ((n+1).choose 2) k)
    (P : RectBlock h ((n+1).choose 2)) (hp : (prefixChartMinor z P).det ≠ 0)
    (hr : (Matrix.of P).rank ≤ z.val.1.val) (x : Fin n → ℝ)
    (hstall : (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => materialSquareRow x)).rank =
      (Matrix.of P).rank) :
    pencilSquares (fun b => coordinateStress n (prefixMaterialPencil z P b)) x = 0 := by
  let G := prefixChartFrame z P
  have hz := prefixChartFrame_mem_kernel z P hp hr
  funext b
  have hcol : (Matrix.of P).mulVec (G.col b) = 0 := congrArg (fun M => Matrix.col M b) hz
  have hrow := equal_appendRank_kills_kernel (Matrix.of P) (materialSquareRow x) hstall (G.col b) hcol
  change materialStress n (G.col b) x x = 0
  exact (materialSquareRow_apply x (G.col b)).symm.trans hrow

/-- The rank lower bound on nonzero members of the actual full prefix
kernel applies to every nonzero combination of our smooth frame. The
normalizing chart and radical minor refer to this very combination. -/
theorem prefixMaterialPencil_regular_or_radical {R : ℕ}
    (z : PrefixKernelChart h ((n+1).choose 2) k)
    (P : RectBlock h ((n+1).choose 2)) (hp : (prefixChartMinor z P).det ≠ 0)
    (hr : (Matrix.of P).rank ≤ z.val.1.val)
    (hmin : ∀ v ∈ (Matrix.of P).mulVecLin.ker, v ≠ 0 → R ≤ (Matrix.of (materialStressEntries n v)).rank)
    (x : Fin n → ℝ) :
    let Q := prefixMaterialPencil z P
    Function.Surjective (pencilSquareDerivative (fun b => coordinateStress n (Q b)) x) ∨
      ∃ (j : Fin k) (u : PencilWitnessCoordinates j) (r : ℕ) (a b : Fin r ↪ Fin n),
        let t := normalizedPencilCoefficients j u
        let D : RectBlock n n := ∑ i, t i • Q i
        R ≤ r ∧ r ≤ n ∧ (Matrix.of D).rank = r ∧
          ((Matrix.of D).submatrix a b).det ≠ 0 ∧ selectedRadicalRows a D x = 0 := by
  apply matrixPencil_regular_or_radical_chart _ (prefixMaterialPencil_symm z P) _ x
  intro t ht
  rw [prefixMaterialPencil_member]
  apply hmin
  · change (Matrix.of P).mulVec ((prefixChartFrame z P).mulVec t) = 0
    rw [Matrix.mulVec_mulVec, prefixChartFrame_mem_kernel z P hp hr, Matrix.zero_mulVec]
  · intro hv
    exact ht ((prefixChartFrame_injective z P hp) (hv.trans (Matrix.mulVec_zero _).symm))

/-- Choose the finite chart from the prefix alone. The choice works for
*every subsequent first* and every rank stall of that first. -/
theorem choosePrefixFrameBeforeAppend
    (P : RectBlock h ((n+1).choose 2)) (hk : k ≤ Module.finrank ℝ (Matrix.of P).mulVecLin.ker) :
    ∃ z : PrefixKernelChart h ((n+1).choose 2) k,
      (Matrix.of P).rank = z.val.1.val ∧ (prefixChartMinor z P).det ≠ 0 ∧
      Function.Injective (prefixChartFrame z P).mulVec ∧ Matrix.of P * prefixChartFrame z P = 0 ∧
      ∀ x : Fin n → ℝ,
        (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => materialSquareRow x)).rank = (Matrix.of P).rank →
        pencilSquares (fun b => coordinateStress n (prefixMaterialPencil z P b)) x = 0 := by
  obtain ⟨z,hr,hp⟩ := exists_attainedPrefixKernelChart P hk
  exact ⟨z,hr,hp,prefixChartFrame_injective z P hp,prefixChartFrame_mem_kernel z P hp hr.le,
    prefixMaterialPencil_stall z P hp hr.le⟩

end ActualStress

section TruePrefix

variable {h l n k : ℕ} {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype K]

/-- The prefix tables have a separate initial block and exactly l
appended earlier scalar squares, all in the same symmetric coordinates. -/
def actualPrefixScoreTable
    (base : X × (K → ℝ × (Fin n → ℝ)) → RectBlock h ((n+1).choose 2))
    (z : X × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ))) : RectBlock (h+l) ((n+1).choose 2) :=
  fun i => Sum.elim (base (z.1,fun a => z.2 (.inl a)))
    (fun j => materialSquareRow (z.2 (.inr j)).2) (finSumFinEquiv.symm i)

theorem contDiffOn_actualPrefixScoreTable
    (base : X × (K → ℝ × (Fin n → ℝ)) → RectBlock h ((n+1).choose 2))
    (O : Set (X × (K → ℝ × (Fin n → ℝ)))) (hbase : ContDiffOn ℝ ∞ base O) :
    ContDiffOn ℝ ∞ (actualPrefixScoreTable (l := l) base)
      ((fun z : X × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ)) => (z.1,fun a => z.2 (.inl a))) ⁻¹' O) := by
  let baseInput := fun z : X × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ)) => (z.1,fun a => z.2 (.inl a))
  have hin : ContDiff ℝ ∞ baseInput :=
    contDiff_fst.prodMk (contDiff_pi.mpr fun a =>
      (contDiff_apply ℝ (fun _ : K ⊕ Fin l => ℝ × (Fin n → ℝ)) (.inl a)).comp contDiff_snd)
  have hbase' := hbase.comp hin.contDiffOn (show MapsTo baseInput (baseInput ⁻¹' O) O from fun _ hz => hz)
  apply contDiffOn_pi.mpr
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : (Fin h ⊕ Fin l) ≃ Fin (h+l)).surjective i
  cases j with
  | inl j =>
    simpa only [actualPrefixScoreTable,Equiv.symm_apply_apply,Sum.elim_inl,baseInput,
      Function.comp_apply] using contDiffOn_pi.mp hbase' j
  | inr j =>
    apply contDiffOn_pi.mpr
    intro a
    have hfirst : ContDiff ℝ ∞ (fun z : X × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ)) => (z.2 (.inr j)).2) :=
      contDiff_snd.comp ((contDiff_apply ℝ (fun _ : K ⊕ Fin l => ℝ × (Fin n → ℝ)) (.inr j)).comp contDiff_snd)
    have hsq : ContDiff ℝ ∞ (fun z : X × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ)) =>
        materialStress n (Pi.single a 1) (z.2 (.inr j)).2 (z.2 (.inr j)).2) :=
      (contDiff_const.clm_apply hfirst).clm_apply hfirst
    simpa only [actualPrefixScoreTable,Equiv.symm_apply_apply,Sum.elim_inr,
      materialSquareRow] using hsq.contDiffOn

/-- An actual global affine parameter variation realizes any prescribed
change of the next material first, fixing the derivative of every
coefficient of the chosen prefix pencil. The base block may be smooth
only on the open chart for its true earlier jets and material point. -/
theorem truePrefixPencil_nextVariation {p : ℕ} {N : Type*} [Fintype N]
    (names : (K ⊕ Fin l) ⊕ Unit ↪ N)
    (raw : (Fin p → ℝ) × X → N → ℝ × (Fin n → ℝ))
    (z : (Fin p → ℝ) × X) (hraw : DifferentiableAt ℝ raw z)
    (honto : Function.Surjective (fderiv ℝ (fun q => raw (q,z.2)) z.1))
    (base : X × (K → ℝ × (Fin n → ℝ)) → RectBlock h ((n+1).choose 2))
    (O : Set (X × (K → ℝ × (Fin n → ℝ)))) (hO : IsOpen O) (hbase : ContDiffOn ℝ ∞ base O)
    (hmem : (z.2,fun a => raw z (names (.inl (.inl a)))) ∈ O)
    (chart : PrefixKernelChart (h+l) ((n+1).choose 2) k) (v : Fin n → ℝ) :
    let input := fun q : (Fin p → ℝ) × X => (q.2,specialJetReadout names (raw q))
    let Q := fun q => prefixMaterialPencil chart (actualPrefixScoreTable base (input q))
    let first := fun q => (ordinaryFirstReadout names (raw q)) ()
    ∃ t : Fin p → ℝ, fderiv ℝ Q z (t,0) = 0 ∧ fderiv ℝ first z (t,0) = v := by
  classical
  let E := Fin n → ℝ
  let Y := X × ((K ⊕ Fin l) → ℝ × E)
  let special := specialJetReadout names (E := E)
  let last : (N → ℝ × E) →L[ℝ] E :=
    (ContinuousLinearMap.proj () : (Unit → E) →L[ℝ] E).comp (ordinaryFirstReadout names)
  let input := fun q : (Fin p → ℝ) × X => (q.2,special (raw q))
  let B := fun y : Y => (y.1, fun a : K => y.2 (.inl a))
  have hb : Continuous B := continuous_fst.prodMk (continuous_pi fun a =>
    (continuous_apply (Sum.inl a : K ⊕ Fin l)).comp continuous_snd)
  have hT := contDiffOn_actualPrefixScoreTable (l := l) base O hbase
  have hdT := (hT.contDiffAt ((hO.preimage hb).mem_nhds (show input z ∈ B ⁻¹' O from hmem))).differentiableAt (by simp)
  have hdQ := (contDiff_prefixMaterialPencil chart).differentiable (by simp) (actualPrefixScoreTable base (input z))
  let D : N → ℝ × E := Pi.single (names (.inr ())) (0,v)
  have hfix : special D = 0 := by
    funext i
    change D (names (.inl i)) = (0 : ℝ × E)
    have hne : names (.inl i) ≠ names (.inr ()) := fun h => Sum.noConfusion (names.injective h)
    simp [D,Pi.single_apply,hne,Ne.symm hne]
  have hlast : last D = v := by
    change (D (names (.inr ()))).2 = v
    simp [D]
  obtain ⟨t,ht⟩ := honto D
  have hslice := (hraw.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have hactual : fderiv ℝ raw z (t,0) = D := (DFunLike.congr_fun hslice t).symm.trans ht
  have hi := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
    (special.hasFDerivAt.comp z hraw.hasFDerivAt)
  have hinput : fderiv ℝ input z (t,0) = 0 := by
    rw [show fderiv ℝ input z = _ from hi.fderiv]
    change ((0 : X),special (fderiv ℝ raw z (t,0))) = 0
    rw [hactual,hfix]
    rfl
  refine ⟨t,?_,?_⟩
  · have hdI : HasFDerivAt input (fderiv ℝ input z) z := hi.differentiableAt.hasFDerivAt
    have hh := (hdQ.hasFDerivAt.comp z (hdT.hasFDerivAt.comp z hdI)).fderiv
    change fderiv ℝ (prefixMaterialPencil chart ∘ actualPrefixScoreTable base ∘ input) z (t,0) = 0
    rw [hh]
    change fderiv ℝ (prefixMaterialPencil chart) (actualPrefixScoreTable base (input z))
      (fderiv ℝ (actualPrefixScoreTable base) (input z) (fderiv ℝ input z (t,0))) = 0
    rw [hinput,map_zero,map_zero]
  · have hh := (last.hasFDerivAt.comp z hraw.hasFDerivAt).fderiv
    change fderiv ℝ ((fun a => last a) ∘ raw) z (t,0) = v
    rw [hh]
    change last (fderiv ℝ raw z (t,0)) = v
    rw [hactual,hlast]

end TruePrefix

section Affine

open CriticalEmbedding.Incidence Manifold
open scoped AtlasParameterInstances

variable {E H M N K : Type*} {p n h l k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype N] [Fintype K]

theorem affinePrefixPencil_nextVariation (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A N) (f₀ : N → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (c : M) (z : (Fin p → ℝ) × E) (hz : z.2 ∈ (extChartAt I c).target)
    (names : (K ⊕ Fin l) ⊕ Unit ↪ N)
    (base : E × (K → ℝ × (Fin n → ℝ)) → RectBlock h ((n+1).choose 2))
    (O : Set (E × (K → ℝ × (Fin n → ℝ)))) (hO : IsOpen O) (hbase : ContDiffOn ℝ ∞ base O)
    (hmem : (z.2,fun a => affineMaterialReadings A coords f₀ b c z (names (.inl (.inl a)))) ∈ O)
    (chart : PrefixKernelChart (h+l) ((n+1).choose 2) k) (v : Fin n → ℝ) :
    let raw := affineMaterialReadings A coords f₀ b c
    let input := fun q : (Fin p → ℝ) × E => (q.2,specialJetReadout names (raw q))
    let Q := fun q => prefixMaterialPencil chart (actualPrefixScoreTable base (input q))
    let first := fun q => (ordinaryFirstReadout names (raw q)) ()
    ∃ t : Fin p → ℝ, fderiv ℝ Q z (t,0) = 0 ∧ fderiv ℝ first z (t,0) = v := by
  have h := affineMaterialReadings_regular A coords f₀ hf b c
  have hz' : z ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target := ⟨mem_univ _,hz⟩
  exact truePrefixPencil_nextVariation names _ z
    ((h.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds hz')).differentiableAt
      (by simp)) (h.2 z hz') base O hO hbase hmem chart v

end Affine

section Causal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n h l k : ℕ}

/-- Input format of the sequential stall normals. The base can carry
the marked plane, numerical fields and initial scores; the additional
rows are exactly the earlier entries of the shared ordinary tuple. -/
def causalPrefixScoreTable (base : X → RectBlock h ((n+1).choose 2))
    (z : X × (Fin l → Fin n → ℝ)) : RectBlock (h+l) ((n+1).choose 2) :=
  fun i => Sum.elim (base z.1) (fun j => materialSquareRow (z.2 j)) (finSumFinEquiv.symm i)

theorem contDiff_causalPrefixScoreTable (base : X → RectBlock h ((n+1).choose 2))
    (hb : ContDiff ℝ ∞ base) : ContDiff ℝ ∞ (causalPrefixScoreTable (l := l) base) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : (Fin h ⊕ Fin l) ≃ Fin (h+l)).surjective i
  cases j with
  | inl j =>
    simpa only [causalPrefixScoreTable,Equiv.symm_apply_apply,Sum.elim_inl,
      Function.comp_def] using (contDiff_pi.mp hb j).comp contDiff_fst
  | inr j =>
    apply contDiff_pi.mpr
    intro a
    have hv : ContDiff ℝ ∞ (fun z : X × (Fin l → Fin n → ℝ) => z.2 j) :=
      (contDiff_apply ℝ (fun _ : Fin l => Fin n → ℝ) j).comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun z : X × (Fin l → Fin n → ℝ) =>
        materialStress n (Pi.single a 1) (z.2 j) (z.2 j)) :=
      (contDiff_const.clm_apply hv).clm_apply hv
    simpa only [causalPrefixScoreTable,Equiv.symm_apply_apply,Sum.elim_inr,materialSquareRow] using hq

def causalPrefixMaterialPencil (base : X → RectBlock h ((n+1).choose 2))
    (chart : PrefixKernelChart (h+l) ((n+1).choose 2) k)
    (z : X × (Fin l → Fin n → ℝ)) : Fin k → RectBlock n n :=
  prefixMaterialPencil chart (causalPrefixScoreTable base z)

theorem contDiff_causalPrefixMaterialPencil (base : X → RectBlock h ((n+1).choose 2))
    (chart : PrefixKernelChart (h+l) ((n+1).choose 2) k) (hb : ContDiff ℝ ∞ base) :
    ContDiff ℝ ∞ (causalPrefixMaterialPencil base chart) :=
  (contDiff_prefixMaterialPencil chart).comp (contDiff_causalPrefixScoreTable base hb)

/-- Given the true prefix, the choice is already fixed for all possible
next values. The frame has identically zero derivative in that new
input when inserted into the full causal argument. -/
theorem causalPrefixPencil_currentDerivative
    (base : X → RectBlock h ((n+1).choose 2)) (chart : PrefixKernelChart (h+l) ((n+1).choose 2) k)
    (hb : ContDiff ℝ ∞ base) (x : X × ((Fin l → Fin n → ℝ) × (Fin n → ℝ))) (v : Fin n → ℝ) :
    fderiv ℝ (fun z : X × ((Fin l → Fin n → ℝ) × (Fin n → ℝ)) =>
      causalPrefixMaterialPencil base chart (z.1,z.2.1)) x (0,(0,v)) = 0 := by
  let L : (X × ((Fin l → Fin n → ℝ) × (Fin n → ℝ))) →L[ℝ] (X × (Fin l → Fin n → ℝ)) :=
    (ContinuousLinearMap.fst ℝ X _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ X _))
  have hh := (((contDiff_causalPrefixMaterialPencil base chart hb).differentiable
    (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv
  change fderiv ℝ ((causalPrefixMaterialPencil base chart) ∘ fun z => L z) x (0,(0,v)) = 0
  rw [hh]
  change fderiv ℝ (causalPrefixMaterialPencil base chart) (L x) (0,0) = 0
  exact map_zero _

end Causal

end CriticalEmbedding.Coefficients
