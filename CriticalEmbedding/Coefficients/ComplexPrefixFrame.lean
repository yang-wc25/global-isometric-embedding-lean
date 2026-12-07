import CriticalEmbedding.Coefficients.PrefixKernelFrame
import CriticalEmbedding.Coefficients.AbsoluteComplexRank
import CriticalEmbedding.Coefficients.ComplexRectangularRank

/-!
# Complex prefix frames on the actual restricted scalar firsts

The prefix scores act on all complex symmetric forms on the material
quotient. A nonzero minor supplies the adjugate frame, determined before
the next first. Its complex pencil extends by ordinary transpose to
ambient forms of the same rank. The reserve on the original real scalar
firsts gives the required rank floor for every nonzero complex member.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.ComplexPrefix

open Function Matrix Set MeasureTheory Manifold Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n a d h k l r N p : ℕ}

abbrev slots (a : ℕ) := (a+1).choose 2

/-- The true stress has one complex coordinate for each unordered pair.
Off-diagonal entries are used twice by the bilinear square. -/
def stressEntries (a : ℕ) : (Fin (slots a) → ℂ) →ₗ[ℂ] Matrix (Fin a) (Fin a) ℂ where
  toFun v := complexSymPivot (fun j => v (stressCoordinateIndex a j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem stressEntries_symm (v : Fin (slots a) → ℂ) : (stressEntries a v).IsSymm :=
  complexSymPivot_symm (r := a) (fun j => v (stressCoordinateIndex a j))

theorem stressEntries_injective : Injective (stressEntries a) := by
  intro v w h
  funext j
  obtain ⟨s,rfl⟩ := (stressCoordinateIndex a).surjective j
  exact Sym2.ind (fun i j => congrFun (congrFun h i) j) s

/-- Complex bilinear square in the same coordinates as the real-slice
quadric exclusion. There is no conjugate transpose. -/
def value (D : ComplexRectBlock a a) (x : Fin a → ℂ) : ℂ :=
  ∑ i, ∑ j, D i j * x i * x j

theorem value_real (D : ComplexRectBlock a a) (x : Fin a → ℝ) :
    value D (realCoefficientSlice a x) = complexCoordinateSquare D x := rfl

private def scoreAt (x : Fin a → ℂ) : (Fin (slots a) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := value (stressEntries a v) x
  map_add' v w := by
    simp only [map_add,value,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul,value,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc] <;> rfl

def squareRow (x : Fin a → ℂ) (j : Fin (slots a)) : ℂ := scoreAt x (Pi.single j 1)

theorem squareRow_apply (x : Fin a → ℂ) (v : Fin (slots a) → ℂ) :
    dotProduct (squareRow x) v = value (stressEntries a v) x := by
  have hv : (∑ j, v j • Pi.single j (1 : ℂ)) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change (∑ j, scoreAt x (Pi.single j 1) * v j) = scoreAt x v
  calc
    _ = ∑ j, scoreAt x (v j • Pi.single j (1 : ℂ)) := by simp [mul_comm]
    _ = scoreAt x v := by rw [← map_sum,hv]

theorem contDiff_squareRow : ContDiff ℂ ∞ (squareRow (a := a)) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℂ ∞ (fun x : Fin a → ℂ => ∑ i, ∑ b, stressEntries a (Pi.single j 1) i b * x i * x b)
  exact ContDiff.sum fun i _ => ContDiff.sum fun b _ =>
    (contDiff_const.mul (contDiff_apply ℂ (fun _ : Fin a => ℂ) i)).mul (contDiff_apply ℂ (fun _ : Fin a => ℂ) b)

section Kernel

def minor (z : PrefixKernelChart h N k) (P : ComplexRectBlock h N) :=
  (Matrix.of P).submatrix z.val.2.1 z.val.2.2

def frame (z : PrefixKernelChart h N k) (P : ComplexRectBlock h N) : Matrix (Fin N) (Fin k) ℂ :=
  prefixKernelFrame z.val.2.1 (completeFirstPivot z.val.2.2).choose (Fin.castLEEmb z.property) (Matrix.of P)

private theorem minor_eq (z : PrefixKernelChart h N k) (P : ComplexRectBlock h N) :
    prefixPivot z.val.2.1 (completeFirstPivot z.val.2.2).choose (Matrix.of P) = minor z P := by
  ext i j
  change P (z.val.2.1 i) ((completeFirstPivot z.val.2.2).choose (.inl j)) = P (z.val.2.1 i) (z.val.2.2 j)
  rw [(completeFirstPivot z.val.2.2).choose_spec]

theorem frame_injective (z : PrefixKernelChart h N k) (P : ComplexRectBlock h N) (hp : (minor z P).det ≠ 0) :
    Injective (frame z P).mulVec :=
  prefixKernelFrame_injective _ _ _ _ ((minor_eq z P).symm ▸ hp)

theorem frame_in_kernel (z : PrefixKernelChart h N k) (P : ComplexRectBlock h N) (hp : (minor z P).det ≠ 0)
    (hr : (Matrix.of P).rank ≤ z.val.1.val) : Matrix.of P * frame z P = 0 :=
  prefixKernelFrame_in_kernel _ _ _ _ ((minor_eq z P).symm ▸ hp) hr

theorem exists_chart (P : ComplexRectBlock h N) (hk : k ≤ Module.finrank ℂ (Matrix.of P).mulVecLin.ker) :
    ∃ z : PrefixKernelChart h N k, (Matrix.of P).rank = z.val.1.val ∧ (minor z P).det ≠ 0 := by
  let A := Matrix.of P
  have hh := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank ℂ A.mulVecLin.ker = _ at hh
  rw [Module.finrank_fin_fun] at hh
  let r : Fin (N+1) := ⟨A.rank,by omega⟩
  obtain ⟨i,j,hp⟩ := existsInvertibleRectangularPivot A
  refine ⟨⟨⟨r,(i,j)⟩,?_⟩,rfl,hp⟩
  change k ≤ N-A.rank
  change k ≤ Module.finrank ℂ A.mulVecLin.ker at hk
  omega

private theorem complex_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : X → Matrix (Fin r) (Fin r) ℂ) (hf : ∀ i j, ContDiff ℂ ∞ (fun x => M x i j)) :
    ContDiff ℂ ∞ (fun x => (M x).det) := by
  have hp (σ : Equiv.Perm (Fin r)) (s : Finset (Fin r)) : ContDiff ℂ ∞ (fun x => ∏ i ∈ s, M x (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℂ ∞ (fun _ : X => (1 : ℂ)))
    | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf (σ i) i).mul ih
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hp σ Finset.univ)

theorem contDiff_frame (z : PrefixKernelChart h N k) :
    ContDiff ℂ ∞ (fun P : ComplexRectBlock h N => (fun i j => frame z P i j : ComplexRectBlock N k)) := by
  let e := (completeFirstPivot z.val.2.2).choose
  let i := z.val.2.1
  let w := Fin.castLEEmb z.property
  let A := fun P : ComplexRectBlock h N => prefixPivot i e (Matrix.of P)
  let B := fun P : ComplexRectBlock h N => prefixFreeBlock i e (Matrix.of P)
  have hp (a b) : ContDiff ℂ ∞ (fun P => A P a b) :=
    (contDiff_apply ℂ (fun _ : Fin N => ℂ) (e (.inl b))).comp
      (contDiff_apply ℂ (fun _ : Fin h => Fin N → ℂ) (i a))
  have hfree (a b) : ContDiff ℂ ∞ (fun P => B P a b) :=
    (contDiff_apply ℂ (fun _ : Fin N => ℂ) (e (.inr b))).comp
      (contDiff_apply ℂ (fun _ : Fin h => Fin N → ℂ) (i a))
  have hd := complex_det A hp
  have ha (a b) : ContDiff ℂ ∞ (fun P => (A P).adjugate a b) := by
    simp_rw [Matrix.adjugate_apply]
    apply complex_det
    intro j l
    by_cases he : j = b
    · subst j; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simpa only [Matrix.updateRow_ne he] using hp j l
  change ContDiff ℂ ∞ (fun P : ComplexRectBlock h N => (fun a b => prefixKernelFrame i e w (Matrix.of P) a b : ComplexRectBlock N k))
  apply contDiff_pi.mpr
  intro j
  obtain ⟨u,rfl⟩ := e.surjective j
  apply contDiff_pi.mpr
  intro b
  cases u with
  | inl j =>
    simp_rw [prefixKernelFrame_at_pivot,Matrix.mul_apply]
    exact (ContDiff.sum (fun s _ => (ha j s).mul (hfree s (w b)))).neg
  | inr j =>
    simp_rw [prefixKernelFrame_at_free]
    by_cases he : j = w b
    · simpa only [if_pos he] using hd
    · simp only [if_neg he]; exact contDiff_const

def pencil (z : PrefixKernelChart h (slots a) k) (P : ComplexRectBlock h (slots a)) : Fin k → ComplexRectBlock a a :=
  fun i => stressEntries a ((frame z P).col i)

theorem pencil_symm (z : PrefixKernelChart h (slots a) k) (P : ComplexRectBlock h (slots a)) (i : Fin k) :
    (Matrix.of (pencil z P i)).IsSymm :=
  stressEntries_symm (a := a) ((frame z P).col i)

theorem contDiff_pencil (z : PrefixKernelChart h (slots a) k) : ContDiff ℂ ∞ (pencil z) := by
  apply contDiff_pi.mpr
  intro b
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact contDiff_pi.mp (contDiff_pi.mp (contDiff_frame z) (stressCoordinateIndex a (Sym2.mk i j))) b

theorem pencil_member (z : PrefixKernelChart h (slots a) k) (P : ComplexRectBlock h (slots a)) (t : Fin k → ℂ) :
    ∑ i, t i • Matrix.of (pencil z P i) = stressEntries a ((frame z P).mulVec t) := by
  let G := frame z P
  have he : (∑ i, t i • G.col i) = G.mulVec t := by
    funext b
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change (∑ i, t i • stressEntries a (G.col i)) = stressEntries a (G.mulVec t)
  rw [← he,map_sum]
  simp only [map_smul]

theorem stalled_square (z : PrefixKernelChart h (slots a) k) (P : ComplexRectBlock h (slots a)) (hp : (minor z P).det ≠ 0)
    (hr : (Matrix.of P).rank ≤ z.val.1.val) (x : Fin a → ℂ)
    (hs : (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow x)).rank = (Matrix.of P).rank) :
    ∀ i, value (pencil z P i) x = 0 := by
  have hz := frame_in_kernel z P hp hr
  intro i
  have hcol : (Matrix.of P).mulVec ((frame z P).col i) = 0 := congrArg (fun M => Matrix.col M i) hz
  have he := equal_appendRank_kills_kernel (Matrix.of P) (squareRow x) hs _ hcol
  exact (squareRow_apply x _).symm.trans he

end Kernel

section Restriction

def extension (T : Matrix (Fin a) (Fin n) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ) :=
  T.transpose * Q * T

theorem extension_symm (T : Matrix (Fin a) (Fin n) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ)
    (hQ : Q.IsSymm) : (extension T Q).IsSymm := by
  change (T.transpose * Q * T).transpose = T.transpose * Q * T
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hQ.eq,Matrix.mul_assoc]

theorem extension_rank_le (T : Matrix (Fin a) (Fin n) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ) :
    (extension T Q).rank ≤ Q.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem recover_extension (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ)
    (hR : T * R = 1) (Q : Matrix (Fin a) (Fin a) ℂ) : extension R (extension T Q) = Q := by
  calc
    _ = (T*R).transpose*Q*(T*R) := by simp only [extension,Matrix.transpose_mul,Matrix.mul_assoc]
    _ = Q := by simp [hR]

theorem extension_rank (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ)
    (hR : T * R = 1) (Q : Matrix (Fin a) (Fin a) ℂ) : (extension T Q).rank = Q.rank := by
  refine le_antisymm (extension_rank_le T Q) ?_
  simpa only [recover_extension T R hR] using extension_rank_le R (extension T Q)

theorem extension_ne_zero (T : Matrix (Fin a) (Fin n) ℂ) (R : Matrix (Fin n) (Fin a) ℂ)
    (hR : T * R = 1) {Q : Matrix (Fin a) (Fin a) ℂ} (hQ : Q ≠ 0) : extension T Q ≠ 0 := by
  intro he
  apply hQ
  rw [← recover_extension T R hR Q,he]
  simp [extension]

theorem value_dot (D : Matrix (Fin a) (Fin a) ℂ) (x : Fin a → ℂ) :
    value D x = dotProduct x (D.mulVec x) := by
  simp only [value,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem value_extension (T : Matrix (Fin a) (Fin n) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ)
    (x : Fin n → ℂ) : value (extension T Q) x = value Q (T.mulVec x) := by
  rw [value_dot,value_dot,extension,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

theorem value_extension_real (T : Matrix (Fin a) (Fin n) ℂ) (Q : Matrix (Fin a) (Fin a) ℂ)
    (x : Fin n → ℝ) : complexCoordinateSquare (extension T Q) x = value Q (T.mulVec (realCoefficientSlice n x)) := by
  exact value_extension T Q (realCoefficientSlice n x)

def extendLinear (T : Matrix (Fin a) (Fin n) ℂ) :
    Matrix (Fin a) (Fin a) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := extension T
  map_add' _ _ := by simp only [extension,Matrix.mul_add,Matrix.add_mul]
  map_smul' c Q := by simp only [extension,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem extend_member (T : Matrix (Fin a) (Fin n) ℂ) (Q : Fin k → ComplexRectBlock a a)
    (t : Fin k → ℂ) : ∑ i, t i • extension T (Matrix.of (Q i)) = extension T (∑ i, t i • Matrix.of (Q i)) := by
  change (∑ i, t i • extendLinear T (Matrix.of (Q i))) = extendLinear T (∑ i, t i • Matrix.of (Q i))
  simp only [map_sum,map_smul]

end Restriction

section Causal

/-- The additional rows use firsts of the same ambient tuple, restricted
by a single material quotient. -/
def appendOrdinary (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (earlier : Fin l → Fin n → ℂ) : ComplexRectBlock (h+l) (slots a) :=
  fun i => Sum.elim B (fun j => squareRow (T.mulVec (earlier j))) (finSumFinEquiv.symm i)

@[simp] theorem appendOrdinary_initial (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (earlier : Fin l → Fin n → ℂ) (i : Fin h) :
    appendOrdinary B T earlier (finSumFinEquiv (.inl i)) = B i := by simp [appendOrdinary]

@[simp] theorem appendOrdinary_earlier (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (earlier : Fin l → Fin n → ℂ) (j : Fin l) :
    appendOrdinary B T earlier (finSumFinEquiv (.inr j)) = squareRow (T.mulVec (earlier j)) := by simp [appendOrdinary]

def causalTable {X : Type*} (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (z : X × (Fin l → Fin n → ℂ)) := appendOrdinary (base z.1) (Matrix.of (plane z.1)) z.2

def causalPencil {X : Type*} (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : X × (Fin l → Fin n → ℂ)) :=
  pencil chart (causalTable base plane z)

theorem contDiff_causalTable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (hb : ContDiff ℂ ∞ base) (ht : ContDiff ℂ ∞ plane) : ContDiff ℂ ∞ (causalTable (l := l) base plane) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
  cases u with
  | inl i =>
    apply contDiff_pi.mpr
    intro j
    simpa only [causalTable,appendOrdinary_initial,Function.comp_def] using
      (contDiff_pi.mp (contDiff_pi.mp hb i) j).comp (contDiff_fst : ContDiff ℂ ∞ (@Prod.fst X (Fin l → Fin n → ℂ)))
  | inr j =>
    simp only [causalTable,appendOrdinary_earlier]
    apply contDiff_squareRow.comp
    apply contDiff_pi.mpr
    intro b
    change ContDiff ℂ ∞ (fun z : X × (Fin l → Fin n → ℂ) => ∑ s, plane z.1 b s * z.2 j s)
    exact ContDiff.sum fun s _ =>
      ((contDiff_pi.mp (contDiff_pi.mp ht b) s).comp contDiff_fst).mul
      (((contDiff_apply ℂ (fun _ : Fin n => ℂ) s).comp
      (contDiff_apply ℂ (fun _ : Fin l => Fin n → ℂ) j)).comp contDiff_snd)

theorem contDiff_causalPencil {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (hb : ContDiff ℂ ∞ base) (ht : ContDiff ℂ ∞ plane) (chart : PrefixKernelChart (h+l) (slots a) k) :
    ContDiff ℂ ∞ (causalPencil base plane chart) :=
  (contDiff_pencil chart).comp (contDiff_causalTable base plane hb ht)

/-- Holding the marking and earlier readings fixed makes every entry of
the chosen pencil constant under a variation of the next first. -/
theorem nextDerivative_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : X × (Fin l → Fin n → ℂ)) (x v : Fin n → ℂ) :
    fderiv ℂ (fun _ : Fin n → ℂ => causalPencil base plane chart z) x v = 0 := by simp

end Causal

section Reserve

/-- Every nonzero ambient form vanishing on this concrete list of
actual real firsts has the specified complex rank. -/
def Reserve (S : ℕ) (raw : Fin r → Fin n → ℝ) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) ℂ, A ≠ 0 → A.IsSymm →
    (∀ j, complexCoordinateSquare A (raw j) = 0) → S+3 ≤ A.rank

theorem ae_reserve {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hdim : Module.finrank ℝ X = n) {C : ℕ} (hn : max 36 (4*C+4) ≤ n)
    (hinv : 2*n*(Nat.sqrt n+1) ≤ r+C*(Nat.sqrt n+1)) (O : Set X) (hO : IsOpen O)
    (raw : (Fin p → ℝ) × X → Fin r → Fin n → ℝ) (hraw : ContDiffOn ℝ ∞ raw (univ ×ˢ O))
    (hsub : ∀ t x, x ∈ O → Function.Surjective (fderiv ℝ (fun c => raw (c,x)) t)) :
    ∀ᵐ t ∂volume, ∀ x ∈ O, Reserve (Nat.sqrt n+1) (raw (t,x)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (complexIsolateReserve_projection_null hdim hn hinv O hO raw hraw hsub)] with t ht
  intro x hx A hne hsym hz
  by_contra! h
  exact ht ⟨x,hx,A,hne,hsym,by omega,hz⟩

/-- Initial material rows, the separate reserve, and the earlier
ordinary sample, in that order. No row uses the next ordinary first. -/
def fundedPrefix (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (reserve : Fin r → Fin n → ℝ) (prior : Fin l → Fin n → ℂ) :=
  appendOrdinary (appendOrdinary B T (fun j => realCoefficientSlice n (reserve j))) T prior

theorem kernel_reserve (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (raw : Fin r → Fin n → ℝ) (prior : Fin l → Fin n → ℂ) (u : Fin (slots a) → ℂ)
    (hu : (Matrix.of (fundedPrefix B T raw prior)).mulVec u = 0) (j : Fin r) :
    complexCoordinateSquare (extension T (stressEntries a u)) (raw j) = 0 := by
  rw [value_extension_real,← squareRow_apply]
  have he := congrFun hu (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr j))))
  simpa only [Matrix.mulVec,Matrix.of_apply,fundedPrefix,appendOrdinary_initial,appendOrdinary_earlier,
    Pi.zero_apply] using he

theorem funded_member_rank {S : ℕ} (B : ComplexRectBlock h (slots a)) (T : Matrix (Fin a) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin a) ℂ) (hR : T * R = 1)
    (raw : Fin r → Fin n → ℝ) (hr : Reserve S raw) (prior : Fin l → Fin n → ℂ)
    (chart : PrefixKernelChart ((h+r)+l) (slots a) k)
    (hp : (minor chart (fundedPrefix B T raw prior)).det ≠ 0)
    (hP : (Matrix.of (fundedPrefix B T raw prior)).rank ≤ chart.val.1.val)
    (s : Fin k → ℂ) (hs : s ≠ 0) :
    S+3 ≤ (∑ i, s i • Matrix.of (pencil chart (fundedPrefix B T raw prior) i)).rank := by
  let P := fundedPrefix B T raw prior
  let F := frame chart P
  have hn : F.mulVec s ≠ 0 := by
    intro he
    apply hs
    apply frame_injective chart P hp
    simpa only [Matrix.mulVec_zero] using he
  have hQ : stressEntries a (F.mulVec s) ≠ 0 := by
    intro he
    exact hn (stressEntries_injective (he.trans (map_zero (stressEntries a)).symm))
  have hz : (Matrix.of P).mulVec (F.mulVec s) = 0 := by
    rw [Matrix.mulVec_mulVec,show Matrix.of P * F = 0 from frame_in_kernel chart P hp hP,Matrix.zero_mulVec]
  rw [pencil_member]
  have hh := hr (extension T (stressEntries a (F.mulVec s))) (extension_ne_zero T R hR hQ)
    (extension_symm T _ (stressEntries_symm _)) (kernel_reserve B T raw prior _ hz)
  simpa only [extension_rank T R hR] using hh

/-- Choose the chart from the earlier tuple. Every nonzero member of
both the restricted and ambient pencils has rank at least S+3. The
same chart works for every next complex first at which rank stalls. -/
theorem choose_before_append {S : ℕ} (B : ComplexRectBlock h (slots a))
    (e : (Fin a ⊕ Fin d) ≃ Fin n) (A : Matrix (Fin a) (Fin d) ℂ)
    (raw : Fin r → Fin n → ℝ) (hr : Reserve S raw) (prior : Fin l → Fin n → ℂ)
    (hk : k ≤ Module.finrank ℂ (Matrix.of (fundedPrefix B (materialGraphPlane e A) raw prior)).mulVecLin.ker) :
    let T := materialGraphPlane e A
    let P := fundedPrefix B T raw prior
    ∃ chart : PrefixKernelChart ((h+r)+l) (slots a) k,
      (minor chart P).det ≠ 0 ∧ (Matrix.of P).rank = chart.val.1.val ∧
      (∀ s : Fin k → ℂ, s ≠ 0 → S+3 ≤ (∑ i, s i • Matrix.of (pencil chart P i)).rank) ∧
      (∀ s : Fin k → ℂ, s ≠ 0 → S+3 ≤ (∑ i, s i • extension T (Matrix.of (pencil chart P i))).rank) ∧
      ∀ x : Fin n → ℂ, (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec x))).rank =
        (Matrix.of P).rank → ∀ i, value (extension T (Matrix.of (pencil chart P i))) x = 0 := by
  let T := materialGraphPlane e A
  let P := fundedPrefix B T raw prior
  obtain ⟨chart,hP,hp⟩ := exists_chart P hk
  obtain ⟨R,hR⟩ := materialGraphPlane_rightInverse e A
  have h := funded_member_rank B T R hR raw hr prior chart hp hP.le
  refine ⟨chart,hp,hP,h,?_,?_⟩
  · intro s hs
    rw [extend_member,extension_rank T R hR]
    exact h s hs
  · intro x hx i
    rw [value_extension]
    exact stalled_square chart P hp hP.le _ hx i

end Reserve

section Ambient

abbrev Mark (h a n : ℕ) := ComplexRectBlock h (slots a) × ComplexRectBlock a n

def ambientPencil {X : Type*} (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : X × (Fin l → Fin n → ℂ)) : Fin k → ComplexRectBlock n n :=
  fun i => extension (Matrix.of (plane z.1)) (Matrix.of (causalPencil base plane chart z i))

theorem ambientPencil_symm {X : Type*} (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : X × (Fin l → Fin n → ℂ)) (i : Fin k) :
    (Matrix.of (ambientPencil base plane chart z i)).IsSymm :=
  extension_symm _ _ (pencil_symm _ _ _)

theorem contDiff_ambientPencil {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (hb : ContDiff ℂ ∞ base) (ht : ContDiff ℂ ∞ plane) (chart : PrefixKernelChart (h+l) (slots a) k) :
    ContDiff ℂ ∞ (ambientPencil base plane chart) := by
  have hQ := contDiff_causalPencil base plane hb ht chart
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro u
  apply contDiff_pi.mpr
  intro v
  change ContDiff ℂ ∞ (fun z : X × (Fin l → Fin n → ℂ) =>
    ∑ j, (∑ b, plane z.1 b u * causalPencil base plane chart z i b j) * plane z.1 j v)
  exact ContDiff.sum fun j _ => (ContDiff.sum fun b _ =>
    ((contDiff_pi.mp (contDiff_pi.mp ht b) u).comp contDiff_fst).mul
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hQ i) b) j)).mul
    ((contDiff_pi.mp (contDiff_pi.mp ht j) v).comp contDiff_fst)

theorem ambientPencil_currentDerivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (base : X → ComplexRectBlock h (slots a)) (plane : X → ComplexRectBlock a n)
    (hb : ContDiff ℂ ∞ base) (ht : ContDiff ℂ ∞ plane) (chart : PrefixKernelChart (h+l) (slots a) k)
    (x : X × ((Fin l → Fin n → ℂ) × (Fin n → ℂ))) (v : Fin n → ℂ) :
    fderiv ℂ (fun z : X × ((Fin l → Fin n → ℂ) × (Fin n → ℂ)) =>
      ambientPencil base plane chart (z.1,z.2.1)) x (0,(0,v)) = 0 := by
  let L : (X × ((Fin l → Fin n → ℂ) × (Fin n → ℂ))) →L[ℂ] (X × (Fin l → Fin n → ℂ)) :=
    (ContinuousLinearMap.fst ℂ X _).prod ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ X _))
  have hh := (((contDiff_ambientPencil base plane hb ht chart).differentiable (by simp) (L x)).hasFDerivAt.comp
    x L.hasFDerivAt).fderiv
  change fderiv ℂ ((ambientPencil base plane chart) ∘ fun z => L z) x (0,(0,v)) = 0
  rw [hh]
  change fderiv ℂ (ambientPencil base plane chart) (L x) (0,0) = 0
  exact map_zero _

/-- With a real material quotient and true real firsts the complex
score is the complexification of the real material square itself. -/
theorem squareRow_real (x : Fin a → ℝ) :
    squareRow (realCoefficientSlice a x) = realCoefficientSlice (slots a) (materialSquareRow x) := by
  funext j
  let P : Matrix (Fin a) (Fin a) ℝ := materialStressEntries a (Pi.single j 1)
  let Q : Matrix (Fin a) (Fin a) ℂ := stressEntries a (Pi.single j 1)
  have entry (b c : Fin a) : Q b c=Complex.ofReal (P b c) := by
    change (Pi.single j (1 : ℂ) : Fin (slots a) → ℂ) (stressCoordinateIndex a (Sym2.mk b c)) =
      Complex.ofReal ((Pi.single j (1 : ℝ) : Fin (slots a) → ℝ) (stressCoordinateIndex a (Sym2.mk b c)))
    by_cases he : stressCoordinateIndex a (Sym2.mk b c)=j
    · simp [Pi.single_apply,he]
    · simp [Pi.single_apply,he,Ne.symm he]
  change (∑ b,∑ c,Q b c*(x b : ℂ)*(x c : ℂ))=Complex.ofReal (coordinateStress a P x x)
  calc
    _ = Complex.ofReal (∑ b,∑ c,P b c*(x b*x c)) := by
      push_cast
      simp only [entry,mul_assoc]
    _ = _ := congrArg Complex.ofReal (coordinateStress_apply P x x).symm

end Ambient

section Physical

open CriticalEmbedding.Incidence

variable {E H M J K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [Fintype J] [Fintype K]

/-- Earlier jets determine both the initial score block and the
material quotient. The ordinary scores are evaluated on precisely the
real first coordinates read from the global material family. -/
def physicalPencil (mark : E × (K → ℝ × (Fin n → ℝ)) → Mark h a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : E × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ))) :=
  ambientPencil (@Prod.fst (ComplexRectBlock h (slots a)) (ComplexRectBlock a n)) Prod.snd chart
    (mark (z.1,fun j => z.2 (.inl j)),fun i => realCoefficientSlice n (z.2 (.inr i)).2)

private theorem physical_differentiableAt (mark : E × (K → ℝ × (Fin n → ℝ)) → Mark h a n)
    (chart : PrefixKernelChart (h+l) (slots a) k) (z : E × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ)))
    (hm : DifferentiableAt ℝ mark (z.1,fun j => z.2 (.inl j))) :
    DifferentiableAt ℝ (physicalPencil mark chart) z := by
  let L : (E × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ))) →L[ℝ] (E × (K → ℝ × (Fin n → ℝ))) :=
    (ContinuousLinearMap.fst ℝ E _).prod
      ((ContinuousLinearMap.pi (fun j : K => ContinuousLinearMap.proj (R := ℝ) (Sum.inl j : K ⊕ Fin l))).comp
        (ContinuousLinearMap.snd ℝ E _))
  let F : (E × ((K ⊕ Fin l) → ℝ × (Fin n → ℝ))) →L[ℝ] (Fin l → Fin n → ℂ) :=
    ContinuousLinearMap.pi fun j => (realCoefficientSlice n).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.proj (Sum.inr j : K ⊕ Fin l)).comp (ContinuousLinearMap.snd ℝ E _)))
  have h := (contDiff_ambientPencil (@Prod.fst (ComplexRectBlock h (slots a)) (ComplexRectBlock a n))
    Prod.snd contDiff_fst contDiff_snd chart).restrict_scalars ℝ
  apply (h.differentiable (by simp) (mark (L z),F z)).comp z
  exact (hm.comp z L.differentiableAt).prodMk F.differentiableAt

/-- An actual affine coefficient variation realizes an arbitrary real
next first and fixes the derivative of the full complex ambient pencil,
including its dependence on earlier jets and the marked material plane. -/
theorem affine_nextVariation (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (c : M) (z : (Fin p → ℝ) × E) (hz : z.2 ∈ (extChartAt I c).target)
    (names : (K ⊕ Fin l) ⊕ Unit ↪ J)
    (mark : E × (K → ℝ × (Fin n → ℝ)) → Mark h a n)
    (hm : DifferentiableAt ℝ mark (z.2,fun i => affineMaterialReadings A coords f₀ b c z (names (.inl (.inl i)))))
    (chart : PrefixKernelChart (h+l) (slots a) k) (v : Fin n → ℝ) :
    let raw := affineMaterialReadings A coords f₀ b c
    let input := fun q : (Fin p → ℝ) × E => (q.2,specialJetReadout names (raw q))
    let Q := fun q => physicalPencil mark chart (input q)
    let first := fun q => realCoefficientSlice n ((ordinaryFirstReadout names (raw q)) ())
    ∃ t : Fin p → ℝ, fderiv ℝ Q z (t,0) = 0 ∧ fderiv ℝ first z (t,0) = realCoefficientSlice n v := by
  let raw := affineMaterialReadings A coords f₀ b c
  let F := Fin n → ℝ
  let special := specialJetReadout names (E := F)
  let last : (J → ℝ × F) →L[ℝ] (Fin n → ℂ) :=
    (realCoefficientSlice n).comp ((ContinuousLinearMap.proj () : (Unit → F) →L[ℝ] F).comp (ordinaryFirstReadout names))
  let input := fun q : (Fin p → ℝ) × E => (q.2,special (raw q))
  have hz' : z ∈ (univ : Set (Fin p → ℝ)) ×ˢ (extChartAt I c).target := ⟨mem_univ _,hz⟩
  have reg := affineMaterialReadings_regular A coords f₀ hf b c
  have hraw : DifferentiableAt ℝ raw z :=
    (reg.1.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) c)).mem_nhds hz')).differentiableAt (by simp)
  let D : J → ℝ × F := Pi.single (names (.inr ())) (0,v)
  have hfix : special D = 0 := by
    funext i
    change (Pi.single (names (.inr ())) ((0:ℝ),v) : J → ℝ × F) (names (.inl i)) = 0
    have hne : names (.inl i) ≠ names (.inr ()) := by
      intro he
      cases names.injective he
    simp [Pi.single_apply,hne,Ne.symm hne]
  have hlast : last D = realCoefficientSlice n v := by
    change realCoefficientSlice n (((Pi.single (names (.inr ())) ((0:ℝ),v) : J → ℝ × F) (names (.inr ()))).2) = _
    simp
  obtain ⟨t,ht⟩ := reg.2 z hz' D
  have hs := (hraw.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv
  have ha : fderiv ℝ raw z (t,0) = D := (DFunLike.congr_fun hs t).symm.trans ht
  have hi := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk (special.hasFDerivAt.comp z hraw.hasFDerivAt)
  have hi₀ : fderiv ℝ input z (t,0) = 0 := by
    rw [show fderiv ℝ input z = _ from hi.fderiv]
    change ((0 : E),special (fderiv ℝ raw z (t,0))) = 0
    rw [ha,hfix]
    rfl
  refine ⟨t,?_,?_⟩
  · have hh := ((physical_differentiableAt mark chart (input z) hm).hasFDerivAt.comp z
      (show HasFDerivAt input (fderiv ℝ input z) z from hi.differentiableAt.hasFDerivAt)).fderiv
    change fderiv ℝ ((physicalPencil mark chart) ∘ input) z (t,0) = 0
    rw [hh]
    change fderiv ℝ (physicalPencil mark chart) (input z) (fderiv ℝ input z (t,0)) = 0
    rw [hi₀,map_zero]
  · have hh := (last.hasFDerivAt.comp z hraw.hasFDerivAt).fderiv
    change fderiv ℝ ((fun u => last u) ∘ raw) z (t,0) = realCoefficientSlice n v
    rw [hh]
    change last (fderiv ℝ raw z (t,0)) = realCoefficientSlice n v
    rw [ha,hlast]

/-- Read the first components for a specified sublist of the original
scalar names. Any vector-valued increment has an exact extension. -/
def reserveReadout (names : Fin r ↪ J) : (J → ℝ × (Fin n → ℝ)) →L[ℝ] (Fin r → Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j => (ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.proj (names j))

theorem reserveReadout_surjective (names : Fin r ↪ J) : Surjective (reserveReadout (n := n) names) := by
  intro w
  let u : Fin r → ℝ × (Fin n → ℝ) := fun i => (0,w i)
  refine ⟨Function.extend names u (fun _ => 0),?_⟩
  exact funext fun j => congrArg Prod.snd (names.injective.extend_apply u (fun _ => 0) j)

/-- Almost every original real scalar perturbation passes every retained
reserve list simultaneously at all points of all material atlas charts. -/
theorem ae_affine_isolate_reserve {C : ℕ} {D : Type*} [Countable D]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (count : D → ℕ) (live : ∀ u, Fin (count u) ↪ J)
    (hn : max 36 (4*C+4) ≤ n) (hinv : ∀ u, 2*n*(Nat.sqrt n+1) ≤ count u+C*(Nat.sqrt n+1)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (u : D), ∀ x ∈ (extChartAt I (c : M)).target,
      Reserve (Nat.sqrt n+1) (fun i => (affineMaterialReadings A coords f₀ b c (t,x) (live u i)).2) := by
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun u => ?_
  let raw := affineMaterialReadings A coords f₀ b (c : M)
  let read := reserveReadout (n := n) (live u)
  let O := (extChartAt I (c : M)).target
  have hO := isOpen_extChartAt_target (I := I) (c : M)
  have reg := affineMaterialReadings_regular A coords f₀ hf b (c : M)
  have hdim : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  apply ae_reserve hdim hn (hinv u) O hO (fun z => read (raw z)) (read.contDiff.comp_contDiffOn reg.1)
  intro t x hx
  have hz : (t,x) ∈ (univ : Set (Fin p → ℝ)) ×ˢ O := ⟨mem_univ _,hx⟩
  have hd : DifferentiableAt ℝ raw (t,x) :=
    (reg.1.contDiffAt ((isOpen_univ.prod hO).mem_nhds hz)).differentiableAt (by simp)
  have pair : DifferentiableAt ℝ (fun s : Fin p → ℝ => (s,x)) t :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt
  have hs : DifferentiableAt ℝ (fun s => raw (s,x)) t :=
    DifferentiableAt.comp (f := fun s : Fin p → ℝ => (s,x)) (g := raw) t hd pair
  have hread : HasFDerivAt (fun s => read (raw (s,x)))
      (read.comp (fderiv ℝ (fun s => raw (s,x)) t)) t :=
    HasFDerivAt.comp (g := fun v => read v) (f := fun s => raw (s,x)) t read.hasFDerivAt hs.hasFDerivAt
  rw [hread.fderiv]
  exact (reserveReadout_surjective (live u)).comp (reg.2 (t,x) hz)

/-- The raw reserve is elected once on the global real affine parameter
space. Every graph chart, earlier tuple, retained sublist and next
ambient first can then be tested on that same scalar parameter. -/
theorem ae_reserve_prefix {C : ℕ} {D : Type*} [Countable D]
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A J) (f₀ : J → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (count : D → ℕ) (live : ∀ u, Fin (count u) ↪ J)
    (hn : max 36 (4*C+4) ≤ n) (hinv : ∀ u, 2*n*(Nat.sqrt n+1) ≤ count u+C*(Nat.sqrt n+1)) :
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ (c : A.centers) (u : D) (x : E), x ∈ (extChartAt I (c : M)).target →
      ∀ (B : ComplexRectBlock h (slots a)) (e : (Fin a ⊕ Fin d) ≃ Fin n) (A₀ : Matrix (Fin a) (Fin d) ℂ)
        (prior : Fin l → Fin n → ℂ),
      let T := materialGraphPlane e A₀
      let raw := fun i => (affineMaterialReadings A coords f₀ b c (t,x) (live u i)).2
      let P := fundedPrefix B T raw prior
      k ≤ Module.finrank ℂ (Matrix.of P).mulVecLin.ker →
      ∃ chart : PrefixKernelChart ((h+count u)+l) (slots a) k,
        (minor chart P).det ≠ 0 ∧ (Matrix.of P).rank = chart.val.1.val ∧
        (∀ s : Fin k → ℂ, s ≠ 0 → Nat.sqrt n+4 ≤ (∑ i, s i • extension T (Matrix.of (pencil chart P i))).rank) ∧
        ∀ v : Fin n → ℂ, (Matrix.fromRows (Matrix.of P) (Matrix.of fun _ : Unit => squareRow (T.mulVec v))).rank =
          (Matrix.of P).rank → ∀ i, value (extension T (Matrix.of (pencil chart P i))) v = 0 := by
  filter_upwards [ae_affine_isolate_reserve A coords f₀ hf b count live hn hinv] with t ht
  intro c u x hx B e A₀ prior T raw P hk
  obtain ⟨z,hz,hP,_,hR,hv⟩ := choose_before_append B e A₀ _ (ht c u x hx) prior hk
  exact ⟨z,hz,hP,hR,hv⟩

end Physical

end CriticalEmbedding.Coefficients.ComplexPrefix
