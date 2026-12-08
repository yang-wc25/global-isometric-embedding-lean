import CriticalEmbedding.SignedPencils.P02.HardyKoszulBlock
import CriticalEmbedding.SignedPencils.P02.FredholmSignSectors
import CriticalEmbedding.SignedPencils.P02.FredholmInvolution
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! # The equivariant index of the normalized Koszul operator

The Hilbert sum over all monomial multidegrees has the finite exterior
face spaces as its summands. The square of the normalized operator is the
identity minus the actual projection onto the constant block. Its odd
part is surjective from the even space, with the fixed constant line as
kernel. The Hardy/symbol comparison uses the concrete weights separately.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open scoped lp

abbrev HardyKoszulHilbert (m : ℕ) := lp (KoszulBlock (m := m)) 2

private theorem blockNorm_le {m : ℕ} (γ : Fin m → ℕ) : ‖hardyKoszulBlock γ‖ ≤ 1 := by
  by_cases h : γ = 0
  · subst γ
    simp [(hardyKoszulBlock_vacuum m).1]
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [hardyKoszulBlock_norm h]

def hardyKoszulDirac (m : ℕ) : HardyKoszulHilbert m →L[ℂ] HardyKoszulHilbert m :=
  lp.mapCLM 2 hardyKoszulBlock zero_le_one blockNorm_le

private theorem parity_norm_for_face_enumeration {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : Fintype (KoszulFaces ι)) (x : KoszulFaceSpace ι) :
    @norm _ (@PiLp.instNorm 2 (KoszulFaces ι) (fun _ => ℂ) f (fun _ => Complex.instNorm))
      (koszulBlockParity x) =
    @norm _ (@PiLp.instNorm 2 (KoszulFaces ι) (fun _ => ℂ) f (fun _ => Complex.instNorm))
      x := by
  have hf : f = Pi.instFintype (α := ι) (β := fun _ : ι => Bool) :=
    Subsingleton.elim _ _
  rw [hf]
  exact koszulBlockParity_norm x

private def blockParityIsometry {m : ℕ} (γ : Fin m → ℕ) :
    KoszulBlock γ →ₗᵢ[ℂ] KoszulBlock γ where
  toLinearMap := koszulBlockParity (ι := KoszulSupport γ)
  norm_map' x := parity_norm_for_face_enumeration (ι := KoszulSupport γ) _ x

private def hilbertSumIsometryMap {α : Type*} (E : α → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] (P : ∀ i, E i →ₗᵢ[ℂ] E i) : lp E 2 →L[ℂ] lp E 2 :=
  lp.mapCLM 2 (fun i => (P i).toContinuousLinearMap) zero_le_one (fun i => by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖P i x‖ ≤ 1 * ‖x‖
    rw [(P i).norm_map, one_mul])

def hardyKoszulParity (m : ℕ) : HardyKoszulHilbert m →L[ℂ] HardyKoszulHilbert m :=
  hilbertSumIsometryMap (KoszulBlock (m := m)) blockParityIsometry

theorem hardyKoszulParity_involution (m : ℕ) (x : HardyKoszulHilbert m) :
    hardyKoszulParity m (hardyKoszulParity m x) = x := by
  apply lp.ext
  funext γ
  exact koszulBlockParity_sq (ι := KoszulSupport γ) (x γ)

theorem hardyKoszulDirac_reversesParity (m : ℕ) (x : HardyKoszulHilbert m) :
    hardyKoszulDirac m (hardyKoszulParity m x) = -hardyKoszulParity m (hardyKoszulDirac m x) := by
  apply lp.ext
  funext γ
  exact koszulCliffordVector_reversesParity (koszulBlockWeight γ) (x γ)

private def vacuumInjection (m : ℕ) :
    KoszulBlock (0 : Fin m → ℕ) →L[ℂ] HardyKoszulHilbert m :=
  lp.singleContinuousLinearMap ℂ (KoszulBlock (m := m)) 2 0

private def vacuumProjection (m : ℕ) : HardyKoszulHilbert m →L[ℂ] HardyKoszulHilbert m :=
  (vacuumInjection m).comp (lp.evalCLM ℂ (KoszulBlock (m := m)) 2 0)

theorem hardyKoszulDirac_square (m : ℕ) :
    (hardyKoszulDirac m).comp (hardyKoszulDirac m) - ContinuousLinearMap.id ℂ _ =
      -vacuumProjection m := by
  ext x : 1
  apply lp.ext
  funext γ
  change hardyKoszulBlock γ (hardyKoszulBlock γ (x γ)) - x γ = -(lp.single 2 0 (x 0) γ)
  by_cases h : γ = 0
  · subst γ
    simp [(hardyKoszulBlock_vacuum m).1]
  · rw [hardyKoszulBlock_involution h,sub_self,lp.single_apply_ne _ _ _ h,neg_zero]

private theorem hardyKoszul_defect_compact (m : ℕ) :
    IsCompactOperator ((hardyKoszulDirac m).comp (hardyKoszulDirac m) -
      ContinuousLinearMap.id ℂ (HardyKoszulHilbert m)) := by
  rw [hardyKoszulDirac_square]
  have h₀ : IsCompactOperator (lp.evalCLM ℂ (KoszulBlock (m := m)) 2 0) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have h : IsCompactOperator (vacuumProjection m) := h₀.clm_comp (vacuumInjection m)
  exact h.neg

abbrev HardyKoszulEven (m : ℕ) := signSector (hardyKoszulParity m) 1
abbrev HardyKoszulOdd (m : ℕ) := signSector (hardyKoszulParity m) (-1)

private theorem evenToOdd (m : ℕ) (x : HardyKoszulHilbert m) (hx : x ∈ HardyKoszulEven m) :
    hardyKoszulDirac m x ∈ HardyKoszulOdd m := by
  have he := hardyKoszulDirac_reversesParity m x
  rw [mem_signSector.mp hx,one_smul] at he
  rw [mem_signSector,neg_one_smul]
  calc
    _ = -(-hardyKoszulParity m (hardyKoszulDirac m x)) := (neg_neg _).symm
    _ = _ := congrArg Neg.neg he.symm

private theorem oddToEven (m : ℕ) (x : HardyKoszulHilbert m) (hx : x ∈ HardyKoszulOdd m) :
    hardyKoszulDirac m x ∈ HardyKoszulEven m := by
  have he := hardyKoszulDirac_reversesParity m x
  rw [mem_signSector.mp hx,neg_one_smul,map_neg,neg_inj] at he
  simpa only [mem_signSector,one_smul] using he.symm

def hardyKoszulPlus (m : ℕ) : HardyKoszulEven m →L[ℂ] HardyKoszulOdd m :=
  (hardyKoszulDirac m).restrict (evenToOdd m)

theorem hardyKoszulPlus_fredholm (m : ℕ) : (hardyKoszulPlus m).IsFredholm :=
  fredholm_restrict_of_compact_parametrix (hardyKoszulDirac m) (hardyKoszulDirac m)
    (hardyKoszul_defect_compact m) (hardyKoszul_defect_compact m)
    (HardyKoszulEven m) (HardyKoszulOdd m) (signSector_closed _ _) (signSector_closed _ _)
    (evenToOdd m) (oddToEven m)

private theorem vacuumParity (m : ℕ) (x : KoszulBlock (0 : Fin m → ℕ)) : koszulBlockParity x = x := by
  letI : IsEmpty (KoszulSupport (0 : Fin m → ℕ)) := ⟨fun i => (Nat.lt_irrefl 0 i.property).elim⟩
  apply (WithLp.ext_iff 2).mpr
  funext s
  change (koszulFaceParity s : ℂ) * x s = x s
  simp [koszulFaceParity]

private theorem odd_vacuum_zero (m : ℕ) (y : HardyKoszulOdd m) : y.val 0 = 0 := by
  have he := congrArg (fun x : HardyKoszulHilbert m => x 0) (mem_signSector.mp y.property)
  change koszulBlockParity (y.val 0) = (-1 : ℂ) • y.val 0 at he
  rw [vacuumParity,neg_one_smul] at he
  apply (WithLp.ext_iff 2).mpr
  funext s
  have hs := congrArg (fun x : KoszulBlock (0 : Fin m → ℕ) => x s) he
  change y.val 0 s = -(y.val 0 s) at hs
  change y.val 0 s = 0
  linear_combination (1/2 : ℂ) * hs

theorem hardyKoszulPlus_surjective (m : ℕ) : Function.Surjective (hardyKoszulPlus m) := by
  intro y
  refine ⟨⟨hardyKoszulDirac m y.val,oddToEven m y.val y.property⟩,Subtype.ext ?_⟩
  apply lp.ext
  funext γ
  change hardyKoszulBlock γ (hardyKoszulBlock γ (y.val γ)) = y.val γ
  by_cases h : γ = 0
  · subst γ
    rw [odd_vacuum_zero,map_zero,map_zero]
  · exact hardyKoszulBlock_involution h _

private theorem kernel_supported (m : ℕ) (x : (hardyKoszulPlus m).ker) {γ : Fin m → ℕ}
    (h : γ ≠ 0) : x.val.val γ = 0 := by
  have he := congrArg (fun y : HardyKoszulOdd m => y.val γ) (show hardyKoszulPlus m x.val = 0 from x.property)
  apply hardyKoszulBlock_injective h
  exact he.trans (map_zero _).symm

private theorem vacuum_even (m : ℕ) (x : KoszulBlock (0 : Fin m → ℕ)) :
    vacuumInjection m x ∈ HardyKoszulEven m := by
  rw [mem_signSector,one_smul]
  apply lp.ext
  funext γ
  change koszulBlockParity (lp.single 2 0 x γ) = lp.single 2 0 x γ
  by_cases h : γ = 0
  · subst γ
    exact vacuumParity m _
  · rw [lp.single_apply_ne _ _ _ h,map_zero]

private def vacuumEvenInjection (m : ℕ) :
    KoszulBlock (0 : Fin m → ℕ) →ₗ[ℂ] HardyKoszulEven m :=
  (vacuumInjection m).toLinearMap.codRestrict _ (vacuum_even m)

def hardyKoszulKernelEquiv (m : ℕ) : (hardyKoszulPlus m).ker ≃ₗ[ℂ] KoszulBlock (0 : Fin m → ℕ) := by
  let f := (lp.evalₗ (𝕜 := ℂ) (KoszulBlock (m := m)) 2 0).comp
    ((HardyKoszulEven m).subtype.comp (hardyKoszulPlus m).ker.subtype)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    apply lp.ext
    funext γ
    by_cases hγ : γ = 0
    · subst γ
      exact h
    · exact (kernel_supported m x hγ).trans (kernel_supported m y hγ).symm
  · intro x
    have hker : vacuumEvenInjection m x ∈ (hardyKoszulPlus m).ker := by
      apply Subtype.ext
      apply lp.ext
      funext γ
      change hardyKoszulBlock γ (lp.single 2 0 x γ) = 0
      by_cases hγ : γ = 0
      · subst γ
        simp [(hardyKoszulBlock_vacuum m).1]
      · rw [lp.single_apply_ne _ _ _ hγ,map_zero]
    refine ⟨⟨vacuumEvenInjection m x,hker⟩, ?_⟩
    exact lp.single_apply_self (E := KoszulBlock (m := m)) 2 0 x

theorem hardyKoszulPlus_kernel_finrank (m : ℕ) : Module.finrank ℂ (hardyKoszulPlus m).ker = 1 :=
  (hardyKoszulKernelEquiv m).finrank_eq.trans (hardyKoszulBlock_vacuum m).2

/-- Antipodal pullback on the polynomial and exterior factors gives the
single sign `(-1)^|γ|` on the entire block. -/
def hardyKoszulAntipodal (m : ℕ) : HardyKoszulHilbert m →L[ℂ] HardyKoszulHilbert m :=
  lp.mapCLM 2 (fun γ => ((-1 : ℂ)^(∑ i, γ i)) • (1 : KoszulBlock γ →L[ℂ] KoszulBlock γ))
    zero_le_one (fun γ => by
      rw [norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp))

private theorem antipodal_apply (m : ℕ) (x : HardyKoszulHilbert m) (γ : Fin m → ℕ) :
    hardyKoszulAntipodal m x γ = ((-1 : ℂ)^(∑ i, γ i)) • x γ := rfl

theorem hardyKoszulAntipodal_involution (m : ℕ) (x : HardyKoszulHilbert m) :
    hardyKoszulAntipodal m (hardyKoszulAntipodal m x) = x := by
  apply lp.ext
  funext γ
  rw [antipodal_apply,antipodal_apply,smul_smul,← mul_pow]
  simp

private theorem antipodal_sector (m : ℕ) (c : ℂ) (x : HardyKoszulHilbert m)
    (hx : x ∈ signSector (hardyKoszulParity m) c) :
    hardyKoszulAntipodal m x ∈ signSector (hardyKoszulParity m) c := by
  rw [mem_signSector]
  apply lp.ext
  funext γ
  have he := congrArg (fun u : HardyKoszulHilbert m => u γ) (mem_signSector.mp hx)
  change koszulBlockParity (x γ) = c • x γ at he
  change koszulBlockParity (((-1 : ℂ)^(∑ i, γ i)) • x γ) =
    c • (((-1 : ℂ)^(∑ i, γ i)) • x γ)
  rw [map_smul,he,smul_comm]

def hardyKoszulSectorAction (m : ℕ) (c : ℂ) :
    signSector (hardyKoszulParity m) c →L[ℂ] signSector (hardyKoszulParity m) c :=
  (hardyKoszulAntipodal m).restrict (antipodal_sector m c)

theorem hardyKoszulPlus_intertwines (m : ℕ) (x : HardyKoszulEven m) :
    hardyKoszulPlus m (hardyKoszulSectorAction m 1 x) =
      hardyKoszulSectorAction m (-1) (hardyKoszulPlus m x) := by
  apply Subtype.ext
  apply lp.ext
  funext γ
  exact map_smul (hardyKoszulBlock γ) ((-1 : ℂ)^(∑ i, γ i)) _

private theorem hardy_indexTrace_of_fixed_line
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F) (a : Module.End ℂ E) (b : Module.End ℂ F)
    (h : ∀ x, T (a x) = b (T x)) (hf : T.IsFredholm)
    (hs : Function.Surjective T) (hk : Module.finrank ℂ T.ker = 1)
    (fixed : ∀ x : T.ker, kernelAction T a b h x = x) :
    fredholmIndexTrace T a b h = 1 := by
  classical
  letI : FiniteDimensional ℂ T.ker := hf.finite_ker
  letI : Subsingleton (F ⧸ T.range) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hs)
  have ha : kernelAction T a b h = LinearMap.id := LinearMap.ext fixed
  have hb : cokernelAction T a b h = 0 := Subsingleton.elim _ _
  simp only [fredholmIndexTrace, ha, hb, map_zero, sub_zero,
    LinearMap.trace_id, hk, Nat.cast_one]

/-- The equivariant Fredholm character of the actual operator on the Hilbert
sum equals one. The dimensions, intertwiners, and fixed action on the
kernel are established for this operator. -/
theorem hardyKoszulPlus_indexTrace (m : ℕ) :
    fredholmIndexTrace (hardyKoszulPlus m) (hardyKoszulSectorAction m 1).toLinearMap
      (hardyKoszulSectorAction m (-1)).toLinearMap (hardyKoszulPlus_intertwines m) = 1 := by
  refine hardy_indexTrace_of_fixed_line (hardyKoszulPlus m)
    (hardyKoszulSectorAction m 1).toLinearMap
    (hardyKoszulSectorAction m (-1)).toLinearMap (hardyKoszulPlus_intertwines m)
    (hardyKoszulPlus_fredholm m) (hardyKoszulPlus_surjective m)
    (hardyKoszulPlus_kernel_finrank m) ?_
  intro x
  apply (hardyKoszulKernelEquiv m).injective
  change hardyKoszulAntipodal m x.val.val 0 = x.val.val 0
  rw [antipodal_apply]
  simp

end CriticalEmbedding.SignedPencils.P02
