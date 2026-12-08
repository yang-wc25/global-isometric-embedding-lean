import CriticalEmbedding.SignedPencils.P02.HardyKoszulIndex

/-! # The multidegree decomposition of the actual Hardy exterior space

The genuine normalized Hardy monomial tensored with the ordered exterior
face is sent to the unit coordinate of its multidegree block. The change
of Hilbert coordinates is an onto linear isometry.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open scoped lp
open Set Submodule

abbrev HardyExteriorIndex (m : ℕ) := KoszulFaces (Fin m) × (Fin m → ℕ)
abbrev KoszulMultidegreeIndex (m : ℕ) := Σ γ : Fin m → ℕ, KoszulFaces (KoszulSupport γ)

def hardyExteriorMultidegree {m : ℕ} (k : HardyExteriorIndex m) (i : Fin m) : ℕ :=
  k.2 i + if k.1 i then 1 else 0

def koszulExtendFace {m : ℕ} {γ : Fin m → ℕ} (s : KoszulFaces (KoszulSupport γ)) :
    KoszulFaces (Fin m) := fun i => if h : 0 < γ i then s ⟨i,h⟩ else false

private def toBlockIndex {m : ℕ} (k : HardyExteriorIndex m) : KoszulMultidegreeIndex m :=
  ⟨hardyExteriorMultidegree k,fun i => k.1 i.val⟩

private def fromBlockIndex {m : ℕ} (k : KoszulMultidegreeIndex m) : HardyExteriorIndex m :=
  (koszulExtendFace k.2,fun i => k.1 i - if koszulExtendFace k.2 i then 1 else 0)

private theorem recover_face {m : ℕ} (k : HardyExteriorIndex m) :
    koszulExtendFace (toBlockIndex k).2 = k.1 := by
  funext i
  by_cases h : 0 < hardyExteriorMultidegree k i
  · simp [toBlockIndex,koszulExtendFace,h]
  · have hb : k.1 i = false := by
      cases e : k.1 i
      · rfl
      · simp [hardyExteriorMultidegree,e] at h
    simp [koszulExtendFace,toBlockIndex,h,hb]

private theorem recover_degree {m : ℕ} (k : KoszulMultidegreeIndex m) :
    hardyExteriorMultidegree (fromBlockIndex k) = k.1 := by
  funext i
  by_cases h : 0 < k.1 i
  · cases he : koszulExtendFace k.2 i <;> simp [fromBlockIndex,hardyExteriorMultidegree,he] <;> omega
  · simp [fromBlockIndex,hardyExteriorMultidegree,koszulExtendFace,h]

theorem koszulFace_heq {m : ℕ} {γ η : Fin m → ℕ} (h : γ = η)
    {s : KoszulFaces (KoszulSupport γ)} {t : KoszulFaces (KoszulSupport η)}
    (hs : ∀ i (hi : 0 < γ i) (hi' : 0 < η i), s ⟨i,hi⟩ = t ⟨i,hi'⟩) : HEq s t := by
  subst η
  apply heq_of_eq
  funext i
  exact hs i.val i.property i.property

def hardyKoszulIndexEquiv (m : ℕ) : HardyExteriorIndex m ≃ KoszulMultidegreeIndex m where
  toFun := toBlockIndex
  invFun := fromBlockIndex
  left_inv k := by
    apply Prod.ext (recover_face k)
    funext i
    change hardyExteriorMultidegree k i - (if koszulExtendFace (toBlockIndex k).2 i then 1 else 0) = k.2 i
    rw [recover_face]
    simp [hardyExteriorMultidegree]
  right_inv k := by
    apply Sigma.ext (recover_degree k)
    apply koszulFace_heq (recover_degree k)
    intro i _ hi
    simp [toBlockIndex,fromBlockIndex,koszulExtendFace,hi]

theorem recover_hardyExterior_face {m : ℕ} (k : HardyExteriorIndex m) :
    koszulExtendFace ((hardyKoszulIndexEquiv m k).2) = k.1 := recover_face k

abbrev HardyExteriorHilbert (m : ℕ) := PiLp 2 (fun _ : KoszulFaces (Fin m) => sphereHardySpace m)

def hardyExteriorMonomial {m : ℕ} (hm : 0 < m) (k : HardyExteriorIndex m) : HardyExteriorHilbert m :=
  PiLp.single 2 k.1 (hardyMonomialBasis hm k.2)

theorem exteriorMonomial_inner {m : ℕ} (hm : 0 < m) (k : HardyExteriorIndex m) (x : HardyExteriorHilbert m) :
    inner ℂ (hardyExteriorMonomial hm k) x = inner ℂ (hardyMonomialBasis hm k.2) (x k.1) := by
  classical
  rw [PiLp.inner_apply,Finset.sum_eq_single k.1]
  · simp [hardyExteriorMonomial]
  · intro s _ hs
    simp [hardyExteriorMonomial,PiLp.single_apply,hs]
  · simp

private theorem exteriorMonomial_orthonormal {m : ℕ} (hm : 0 < m) :
    Orthonormal ℂ (hardyExteriorMonomial hm) := by
  constructor
  · intro k
    simp [hardyExteriorMonomial,(hardyMonomialBasis hm).orthonormal.1]
  · rintro ⟨s,a⟩ ⟨t,b⟩ hne
    rw [exteriorMonomial_inner]
    by_cases h : s = t
    · subst t
      have hab : a ≠ b := fun e => hne (Prod.ext rfl e)
      simpa [hardyExteriorMonomial] using (hardyMonomialBasis hm).orthonormal.2 hab
    · simp [hardyExteriorMonomial,PiLp.single_apply,h]

def hardyExteriorBasis {m : ℕ} (hm : 0 < m) : HilbertBasis (HardyExteriorIndex m) ℂ (HardyExteriorHilbert m) := by
  apply HilbertBasis.mkOfOrthogonalEqBot (exteriorMonomial_orthonormal hm)
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply (WithLp.ext_iff 2).mpr
  funext s
  apply (hardyMonomialBasis hm).repr.injective
  apply lp.ext
  funext a
  have he := Submodule.inner_right_of_mem_orthogonal
    (subset_span (mem_range_self (f := hardyExteriorMonomial hm) (s,a))) hx
  rw [exteriorMonomial_inner] at he
  simpa [HilbertBasis.repr_apply_apply] using he

def koszulBlockUnit {m : ℕ} (k : KoszulMultidegreeIndex m) : HardyKoszulHilbert m :=
  lp.single 2 k.1 (EuclideanSpace.single k.2 1)

theorem koszulBlockUnit_inner {m : ℕ} (k : KoszulMultidegreeIndex m) (x : HardyKoszulHilbert m) :
    inner ℂ (koszulBlockUnit k) x = x k.1 k.2 := by
  simp [koszulBlockUnit,lp.inner_single_left,EuclideanSpace.inner_single_left]

private theorem blockUnit_orthonormal (m : ℕ) : Orthonormal ℂ (koszulBlockUnit (m := m)) := by
  classical
  constructor
  · intro k
    simp [koszulBlockUnit,lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  · rintro ⟨γ,s⟩ ⟨η,t⟩ hne
    rw [koszulBlockUnit_inner]
    by_cases h : γ = η
    · subst η
      have hst : s ≠ t := fun e => hne (by rw [e])
      simp [koszulBlockUnit,PiLp.single_apply,hst]
    · have off : (koszulBlockUnit (m := m) ⟨η,t⟩) γ = 0 :=
        lp.single_apply_ne (E := KoszulBlock (m := m)) 2 η (EuclideanSpace.single t (1:ℂ)) h
      exact congrArg (fun v : KoszulBlock γ => v s) off

private def physicalBlockUnit {m : ℕ} (k : HardyExteriorIndex m) : HardyKoszulHilbert m :=
  koszulBlockUnit (hardyKoszulIndexEquiv m k)

def hardyBlockBasis (m : ℕ) : HilbertBasis (HardyExteriorIndex m) ℂ (HardyKoszulHilbert m) := by
  apply HilbertBasis.mkOfOrthogonalEqBot ((blockUnit_orthonormal m).comp _ (hardyKoszulIndexEquiv m).injective)
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply lp.ext
  funext γ
  apply (WithLp.ext_iff 2).mpr
  funext s
  let k := (hardyKoszulIndexEquiv m).symm ⟨γ,s⟩
  have he := Submodule.inner_right_of_mem_orthogonal
    (subset_span (mem_range_self (f := physicalBlockUnit) k)) hx
  change inner ℂ (koszulBlockUnit ((hardyKoszulIndexEquiv m) ((hardyKoszulIndexEquiv m).symm ⟨γ,s⟩))) x = 0 at he
  simpa only [Equiv.apply_symm_apply,koszulBlockUnit_inner,lp.coeFn_zero,Pi.zero_apply,
    PiLp.zero_apply] using he

def hardyKoszulCoordinates {m : ℕ} (hm : 0 < m) : HardyExteriorHilbert m ≃ₗᵢ[ℂ] HardyKoszulHilbert m :=
  (hardyExteriorBasis hm).repr.trans (hardyBlockBasis m).repr.symm

theorem hardyKoszulCoordinates_monomial {m : ℕ} (hm : 0 < m) (k : HardyExteriorIndex m) :
    hardyKoszulCoordinates hm (hardyExteriorMonomial hm k) =
      koszulBlockUnit (hardyKoszulIndexEquiv m k) := by
  classical
  have hx : hardyExteriorBasis hm k = hardyExteriorMonomial hm k := by
    simp [hardyExteriorBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hy : hardyBlockBasis m k = koszulBlockUnit (hardyKoszulIndexEquiv m k) := by
    simp [hardyBlockBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [← hx,← hy]
  apply (hardyBlockBasis m).repr.injective
  change (hardyBlockBasis m).repr ((hardyBlockBasis m).repr.symm _) = _
  calc
    _ = (hardyExteriorBasis hm).repr ((hardyExteriorBasis hm) k) :=
      (hardyBlockBasis m).repr.apply_symm_apply _
    _ = lp.single 2 k (1:ℂ) := (hardyExteriorBasis hm).repr_self k
    _ = _ := ((hardyBlockBasis m).repr_self k).symm

end CriticalEmbedding.SignedPencils.P02
