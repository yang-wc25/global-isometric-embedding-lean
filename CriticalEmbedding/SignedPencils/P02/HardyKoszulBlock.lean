import CriticalEmbedding.SignedPencils.P02.HardyMonomialMoments

/-! # The finite Koszul complex of each Hardy monomial multidegree

For a polynomial exponent `a` and an exterior face `s`, the tuple
`γᵢ = aᵢ + 1_{i ∈ s}` is preserved by both the Hardy contraction and
its adjoint. The exterior faces in the block are exactly the subsets of
the support of `γ`. Here the signed flips implement wedge plus contraction
on the ordinary ordered exterior basis. The normalized Koszul matrix is
an actual self-adjoint involution on every positive block.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open scoped BigOperators

section Faces

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

abbrev KoszulFaces (ι : Type*) := ι → Bool
abbrev KoszulFaceSpace (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (KoszulFaces ι)

def koszulFlip (i : ι) (s : KoszulFaces ι) : KoszulFaces ι :=
  fun k => if k = i then !(s k) else s k

theorem koszulFlip_self (i : ι) (s : KoszulFaces ι) : koszulFlip i (koszulFlip i s) = s := by
  funext k
  by_cases h : k = i <;> simp [koszulFlip,h]

theorem koszulFlip_comm (i j : ι) (s : KoszulFaces ι) :
    koszulFlip i (koszulFlip j s) = koszulFlip j (koszulFlip i s) := by
  by_cases h : i = j
  · subst j
    rfl
  · funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all [koszulFlip]

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

private theorem bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

private def prefixFactor (j : ι) (s : KoszulFaces ι) (k : ι) : ℝ :=
  if k < j then bitSign (s k) else 1

def koszulFaceSign (j : ι) (s : KoszulFaces ι) : ℝ := ∏ k, prefixFactor j s k

theorem koszulFaceSign_eq_prod (j : ι) (s : KoszulFaces ι) :
    koszulFaceSign j s = ∏ k, (if k < j ∧ s k = true then (-1 : ℝ) else 1) := by
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : k < j <;> cases hb : s k <;> simp [prefixFactor,bitSign,h,hb]

theorem koszulFaceSign_sq (j : ι) (s : KoszulFaces ι) :
    koszulFaceSign j s * koszulFaceSign j s = 1 := by
  simp only [koszulFaceSign,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  by_cases h : k < j <;> simp [prefixFactor,h,bitSign_sq]

theorem koszulFaceSign_flip (j i : ι) (s : KoszulFaces ι) :
    koszulFaceSign j (koszulFlip i s) =
      if i < j then -koszulFaceSign j s else koszulFaceSign j s := by
  classical
  let U := (Finset.univ : Finset ι).erase i
  have hU : ∏ k ∈ U, prefixFactor j (koszulFlip i s) k = ∏ k ∈ U, prefixFactor j s k := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [prefixFactor,koszulFlip,Finset.ne_of_mem_erase hk]
  have split (t : KoszulFaces ι) :
      koszulFaceSign j t = prefixFactor j t i * ∏ k ∈ U, prefixFactor j t k :=
    (Finset.univ.mul_prod_erase (prefixFactor j t) (Finset.mem_univ i)).symm
  rw [split,split s,hU]
  by_cases h : i < j <;> simp [prefixFactor,koszulFlip,h,bitSign_not]

/-- Wedge by the ordered basis element plus contraction by its dual. -/
def koszulClifford (i : ι) : Module.End ℂ (KoszulFaceSpace ι) where
  toFun x := WithLp.toLp 2 (fun s => (koszulFaceSign i s : ℂ) * x (koszulFlip i s))
  map_add' x y := (WithLp.ext_iff 2).mpr (funext fun _ => mul_add _ _ _)
  map_smul' c x := by
    apply (WithLp.ext_iff 2).mpr
    funext s
    change (koszulFaceSign i s : ℂ) * (c * x (koszulFlip i s)) =
      c * ((koszulFaceSign i s : ℂ) * x (koszulFlip i s))
    exact mul_left_comm _ _ _

private theorem koszulClifford_at (i : ι) (x : KoszulFaceSpace ι) (s : KoszulFaces ι) :
    koszulClifford i x s = (koszulFaceSign i s : ℂ) * x (koszulFlip i s) := rfl

theorem koszulClifford_involution (i : ι) :
    koszulClifford i * koszulClifford i = 1 := by
  ext x : 1
  apply (WithLp.ext_iff 2).mpr
  funext s
  change (koszulFaceSign i s : ℂ) * ((koszulFaceSign i (koszulFlip i s) : ℂ) *
    x (koszulFlip i (koszulFlip i s))) = x s
  rw [koszulFaceSign_flip,if_neg (lt_irrefl _),koszulFlip_self,← mul_assoc,
    ← Complex.ofReal_mul,koszulFaceSign_sq,Complex.ofReal_one,one_mul]

theorem koszulClifford_anticommute {i j : ι} (hij : i ≠ j) :
    koszulClifford i * koszulClifford j + koszulClifford j * koszulClifford i = 0 := by
  ext x : 1
  apply (WithLp.ext_iff 2).mpr
  funext s
  change (koszulFaceSign i s : ℂ) * ((koszulFaceSign j (koszulFlip i s) : ℂ) *
    x (koszulFlip j (koszulFlip i s))) +
    (koszulFaceSign j s : ℂ) * ((koszulFaceSign i (koszulFlip j s) : ℂ) *
    x (koszulFlip i (koszulFlip j s))) = 0
  rw [koszulFlip_comm i j,koszulFaceSign_flip,koszulFaceSign_flip]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [if_pos h,if_neg (not_lt.mpr h.le),Complex.ofReal_neg]
    ring
  · simp only [if_pos h,if_neg (not_lt.mpr h.le),Complex.ofReal_neg]
    ring

theorem koszulClifford_symmetric (i : ι) (x y : KoszulFaceSpace ι) :
    inner ℂ (koszulClifford i x) y = inner ℂ x (koszulClifford i y) := by
  classical
  let e : KoszulFaces ι ≃ KoszulFaces ι :=
    ⟨koszulFlip i,koszulFlip i,koszulFlip_self i,koszulFlip_self i⟩
  rw [PiLp.inner_apply,PiLp.inner_apply]
  calc
    _ = ∑ s, inner ℂ (x (koszulFlip i s))
        ((koszulFaceSign i (koszulFlip i s) : ℂ) * y (koszulFlip i (koszulFlip i s))) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [koszulFlip_self,koszulFaceSign_flip,if_neg (lt_irrefl _)]
      change inner ℂ ((koszulFaceSign i s : ℂ) • x (koszulFlip i s)) (y s) =
        inner ℂ (x (koszulFlip i s)) ((koszulFaceSign i s : ℂ) • y s)
      rw [inner_smul_left (𝕜 := ℂ) _ _ (koszulFaceSign i s : ℂ),
        inner_smul_right (𝕜 := ℂ) _ _ (koszulFaceSign i s : ℂ),Complex.conj_ofReal]
    _ = _ := by
      simpa only [e,koszulClifford_at,Equiv.coe_fn_mk] using
        e.sum_comp (fun s => inner ℂ (x s) (koszulClifford i y s))

def koszulCliffordVector (v : ι → ℝ) : Module.End ℂ (KoszulFaceSpace ι) :=
  ∑ i, (v i : ℂ) • koszulClifford i

theorem koszulCliffordVector_square (v : ι → ℝ) :
    koszulCliffordVector v * koszulCliffordVector v =
      (∑ i, (v i : ℂ)^2) • (1 : Module.End ℂ (KoszulFaceSpace ι)) := by
  classical
  let F (i j : ι) := ((v i : ℂ) * v j) • (koszulClifford i * koszulClifford j)
  let D := koszulCliffordVector v
  have hmul : D * D = ∑ i, ∑ j, F i j := by
    change (∑ i, (v i : ℂ) • koszulClifford i) * (∑ j, (v j : ℂ) • koszulClifford j) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ((v i : ℂ) • koszulClifford i) * ((v j : ℂ) • koszulClifford j) = _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have hpair (i j : ι) : F i j + F j i =
      if i = j then ((v i : ℂ)^2) • ((1 : Module.End ℂ (KoszulFaceSpace ι)) + 1) else 0 := by
    by_cases h : i = j
    · subst j
      simp [F,koszulClifford_involution,smul_add,pow_two]
    · rw [if_neg h]
      change _ • _ + ((v j : ℂ) * v i) • _ = 0
      rw [mul_comm (v j : ℂ) (v i : ℂ),← smul_add,koszulClifford_anticommute h,smul_zero]
  have hd : D * D + D * D =
      (∑ i, (v i : ℂ)^2) • (1 : Module.End ℂ (KoszulFaceSpace ι)) +
      (∑ i, (v i : ℂ)^2) • (1 : Module.End ℂ (KoszulFaceSpace ι)) := by
    calc
      _ = (∑ i, ∑ j, F i j) + (∑ i, ∑ j, F j i) := by rw [hmul]; congr 1; rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (F i j + F j i) := by simp only [Finset.sum_add_distrib]
      _ = _ := by simp [hpair,Finset.sum_smul,smul_add,Finset.sum_add_distrib]
  have h2 : (2 : ℂ) •
      (D*D - (∑ i, (v i : ℂ)^2) • (1 : Module.End ℂ (KoszulFaceSpace ι))) = 0 := by
    simp only [smul_sub,two_smul,sub_eq_zero]
    exact hd
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (by norm_num))

theorem koszulCliffordVector_symmetric (v : ι → ℝ) (x y : KoszulFaceSpace ι) :
    inner ℂ (koszulCliffordVector v x) y = inner ℂ x (koszulCliffordVector v y) := by
  simp only [koszulCliffordVector,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,koszulClifford_symmetric,Complex.conj_ofReal]

private abbrev koszulFaceInner (ι : Type*) [Fintype ι] [LinearOrder ι] :
    KoszulFaceSpace ι → KoszulFaceSpace ι → ℂ := inner ℂ

/-- Keep the operator and its inner-product identity in the same finite
face space when specializing the support of a multidegree. -/
private def symmetricCliffordOperator (v : ι → ℝ) :
    {T : KoszulFaceSpace ι →L[ℂ] KoszulFaceSpace ι //
      ∀ x y : KoszulFaceSpace ι, koszulFaceInner ι (T x) y = koszulFaceInner ι x (T y)} :=
  ⟨LinearMap.toContinuousLinearMap (koszulCliffordVector v),koszulCliffordVector_symmetric v⟩

def koszulFaceParity (s : KoszulFaces ι) : ℝ := ∏ k, bitSign (s k)

theorem koszulFaceParity_pow (s : KoszulFaces ι) :
    (koszulFaceParity s : ℂ) = (-1 : ℂ)^(∑ i, if s i then 1 else 0 : ℕ) := by
  rw [koszulFaceParity,Complex.ofReal_prod,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases h : s i <;> simp [bitSign,h]

theorem koszulFaceParity_sq (s : KoszulFaces ι) : koszulFaceParity s * koszulFaceParity s = 1 := by
  simp [koszulFaceParity,← Finset.prod_mul_distrib,bitSign_sq]

theorem koszulFaceParity_flip (i : ι) (s : KoszulFaces ι) :
    koszulFaceParity (koszulFlip i s) = -koszulFaceParity s := by
  classical
  let U := (Finset.univ : Finset ι).erase i
  have split (t : KoszulFaces ι) : koszulFaceParity t = bitSign (t i) * ∏ k ∈ U, bitSign (t k) :=
    (Finset.univ.mul_prod_erase _ (Finset.mem_univ i)).symm
  have hU : ∏ k ∈ U, bitSign (koszulFlip i s k) = ∏ k ∈ U, bitSign (s k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [koszulFlip,Finset.ne_of_mem_erase hk]
  rw [split,split s,hU]
  simp [koszulFlip,bitSign_not]

def koszulBlockParity : Module.End ℂ (KoszulFaceSpace ι) where
  toFun x := WithLp.toLp 2 (fun s => (koszulFaceParity s : ℂ) * x s)
  map_add' x y := (WithLp.ext_iff 2).mpr (funext fun _ => mul_add _ _ _)
  map_smul' c x := by
    apply (WithLp.ext_iff 2).mpr
    funext s
    change (koszulFaceParity s : ℂ) * (c * x s) = c * ((koszulFaceParity s : ℂ) * x s)
    exact mul_left_comm _ _ _

theorem koszulBlockParity_sq (x : KoszulFaceSpace ι) : koszulBlockParity (koszulBlockParity x) = x := by
  apply (WithLp.ext_iff 2).mpr
  funext s
  change (koszulFaceParity s : ℂ) * ((koszulFaceParity s : ℂ) * x s) = x s
  rw [← mul_assoc,← Complex.ofReal_mul,koszulFaceParity_sq,Complex.ofReal_one,one_mul]

theorem koszulBlockParity_norm (x : KoszulFaceSpace ι) : ‖koszulBlockParity x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro s _
  change ‖(koszulFaceParity s : ℂ) * x s‖^2 = ‖x s‖^2
  have h : |koszulFaceParity s|^2 = 1 := by
    rw [sq_abs,pow_two,koszulFaceParity_sq]
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,h,one_mul]

theorem koszulClifford_reversesParity (i : ι) (x : KoszulFaceSpace ι) :
    koszulClifford i (koszulBlockParity x) = -koszulBlockParity (koszulClifford i x) := by
  apply (WithLp.ext_iff 2).mpr
  funext s
  change (koszulFaceSign i s : ℂ) * ((koszulFaceParity (koszulFlip i s) : ℂ) * x (koszulFlip i s)) =
    -((koszulFaceParity s : ℂ) * ((koszulFaceSign i s : ℂ) * x (koszulFlip i s)))
  rw [koszulFaceParity_flip,Complex.ofReal_neg]
  ring

theorem koszulCliffordVector_reversesParity (v : ι → ℝ) (x : KoszulFaceSpace ι) :
    koszulCliffordVector v (koszulBlockParity x) = -koszulBlockParity (koszulCliffordVector v x) := by
  simp [koszulCliffordVector,koszulClifford_reversesParity,Finset.sum_neg_distrib]

end Faces

abbrev KoszulSupport {m : ℕ} (γ : Fin m → ℕ) := { i : Fin m // 0 < γ i }

abbrev KoszulBlock {m : ℕ} (γ : Fin m → ℕ) := KoszulFaceSpace (KoszulSupport γ)

def koszulBlockDegree {m : ℕ} (γ : Fin m → ℕ) : ℝ := ∑ i : KoszulSupport γ, (γ i.val : ℝ)

def koszulBlockWeight {m : ℕ} (γ : Fin m → ℕ) (i : KoszulSupport γ) : ℝ :=
  Real.sqrt ((γ i.val : ℝ) / koszulBlockDegree γ)

def hardyKoszulBlock {m : ℕ} (γ : Fin m → ℕ) : KoszulBlock γ →L[ℂ] KoszulBlock γ :=
  (symmetricCliffordOperator (ι := KoszulSupport γ) (koszulBlockWeight γ)).val

private theorem hardyKoszulBlock_at {m : ℕ} (γ : Fin m → ℕ) (x : KoszulBlock γ) :
    hardyKoszulBlock γ x = koszulCliffordVector (koszulBlockWeight γ) x := rfl

theorem koszulBlockDegree_pos {m : ℕ} {γ : Fin m → ℕ} (h : γ ≠ 0) : 0 < koszulBlockDegree γ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hi' : 0 < γ i := Nat.pos_of_ne_zero hi
  let j : KoszulSupport γ := ⟨i,hi'⟩
  exact (by exact_mod_cast hi' : 0 < (γ j.val : ℝ)).trans_le
    (Finset.single_le_sum (fun k _ => Nat.cast_nonneg (γ k.val)) (Finset.mem_univ j))

/-- The true finite block has no kernel at any positive multidegree. -/
theorem hardyKoszulBlock_involution {m : ℕ} {γ : Fin m → ℕ} (h : γ ≠ 0)
    (x : KoszulBlock γ) : hardyKoszulBlock γ (hardyKoszulBlock γ x) = x := by
  have hd := koszulBlockDegree_pos h
  have hw : (∑ i, (koszulBlockWeight γ i : ℂ)^2) = 1 := by
    have hr : ∑ i, (koszulBlockWeight γ i)^2 = 1 := by
      simp only [koszulBlockWeight,Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hd.le),
        ← Finset.sum_div]
      exact div_self hd.ne'
    exact_mod_cast hr
  simp only [hardyKoszulBlock_at]
  change (koszulCliffordVector (koszulBlockWeight γ) *
    koszulCliffordVector (koszulBlockWeight γ)) x = x
  rw [koszulCliffordVector_square,hw,one_smul,Module.End.one_apply]

theorem hardyKoszulBlock_injective {m : ℕ} {γ : Fin m → ℕ} (h : γ ≠ 0) :
    Function.Injective (hardyKoszulBlock γ) :=
  Function.LeftInverse.injective (hardyKoszulBlock_involution h)

theorem hardyKoszulBlock_symmetric {m : ℕ} (γ : Fin m → ℕ) (x y : KoszulBlock γ) :
    koszulFaceInner (KoszulSupport γ) (hardyKoszulBlock γ x) y =
      koszulFaceInner (KoszulSupport γ) x (hardyKoszulBlock γ y) :=
  (symmetricCliffordOperator (ι := KoszulSupport γ) (koszulBlockWeight γ)).property x y

private theorem clifford_norm_at_involutive_vector {ι : Type*} [Fintype ι] [LinearOrder ι]
    (v : ι → ℝ) (x : KoszulFaceSpace ι)
    (h : koszulCliffordVector v (koszulCliffordVector v x) = x) :
    ‖koszulCliffordVector v x‖ = ‖x‖ := by
  have he := koszulCliffordVector_symmetric v x (koszulCliffordVector v x)
  rw [h] at he
  exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) (koszulCliffordVector v x)).trans
    ((congrArg (fun z : ℂ => Real.sqrt z.re) he).trans (norm_eq_sqrt_re_inner (𝕜 := ℂ) x).symm)

/-- The finite Hilbert norm is independent of the enumeration used
for the faces. In particular the subtype and ordered-support decisions
produce equal norms even when their enumerations do not reduce alike. -/
private theorem hilbert_face_norm_transport {α : Type*} {f g : Fintype α}
    {u v : PiLp 2 (fun _ : α => ℂ)}
    (h : @norm _ (@PiLp.instNorm 2 α (fun _ => ℂ) f (fun _ => Complex.instNorm)) u =
      @norm _ (@PiLp.instNorm 2 α (fun _ => ℂ) f (fun _ => Complex.instNorm)) v) :
    @norm _ (@PiLp.instNorm 2 α (fun _ => ℂ) g (fun _ => Complex.instNorm)) u =
      @norm _ (@PiLp.instNorm 2 α (fun _ => ℂ) g (fun _ => Complex.instNorm)) v := by
  cases Subsingleton.elim f g
  exact h

theorem hardyKoszulBlock_norm {m : ℕ} {γ : Fin m → ℕ} (h : γ ≠ 0) (x : KoszulBlock γ) :
    ‖hardyKoszulBlock γ x‖ = ‖x‖ := by
  have hi := hardyKoszulBlock_involution h x
  simp only [hardyKoszulBlock_at] at hi ⊢
  exact hilbert_face_norm_transport (clifford_norm_at_involutive_vector (koszulBlockWeight γ) x hi)

theorem hardyKoszulBlock_vacuum (m : ℕ) :
    hardyKoszulBlock (0 : Fin m → ℕ) = 0 ∧
      Module.finrank ℂ (KoszulBlock (0 : Fin m → ℕ)) = 1 := by
  letI : IsEmpty (KoszulSupport (0 : Fin m → ℕ)) := ⟨fun i => (Nat.lt_irrefl 0 i.property).elim⟩
  constructor
  · ext x : 1
    simp [hardyKoszulBlock_at,koszulCliffordVector]
  · simp [KoszulBlock,KoszulFaceSpace,KoszulFaces]

end CriticalEmbedding.SignedPencils.P02
