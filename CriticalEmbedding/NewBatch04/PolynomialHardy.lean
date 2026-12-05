module

public import CriticalEmbedding.NewBatch04.HardyNormalization
public import CriticalEmbedding.NewBatch04.PolynomialKoszul

/-!
# Inserting complex polynomials into Hardy coefficient space

Multiply each monomial coefficient by its positive normalization. This defines a
linear injection on actual multivariate polynomials. Multiplication by a coordinate
intertwines with the corresponding bounded weighted shift of lines 1684–1689.
-/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

variable {m : ℕ}

/-- Convert finite-support exponents on the finite variable set into Hardy indices. -/
def hardyExponentEquiv (m : ℕ) : (Fin m →₀ ℕ) ≃ HardyIndex m :=
  Finsupp.equivFunOnFinite

theorem hardyExponentEquiv_add_single (j : Fin m) (α : Fin m →₀ ℕ) :
    hardyExponentEquiv m (α + Finsupp.single j 1) = raise j (hardyExponentEquiv m α) := by
  change (α : Fin m → ℕ) + ((Finsupp.single j 1 : Fin m →₀ ℕ) : Fin m → ℕ) =
    (α : Fin m → ℕ) + Pi.single j 1
  rw [Finsupp.single_eq_pi_single]

theorem degree_hardyExponentEquiv (α : Fin m →₀ ℕ) :
    degree (hardyExponentEquiv m α) = α.sum (fun _ n ↦ n) := by
  symm
  exact Finsupp.sum_fintype _ _ (fun _ ↦ rfl)

theorem normalizedCoeff_support (p : KoszulPolynomial m) :
    Function.support (fun a : HardyIndex m ↦
      (hardyMonomialNorm a : ℂ) * p.coeff ((hardyExponentEquiv m).symm a)) =
      (hardyExponentEquiv m) '' (p.support : Set (Fin m →₀ ℕ)) := by
  ext a
  have hn : (hardyMonomialNorm a : ℂ) ≠ 0 := by exact_mod_cast hardyMonomialNorm_ne_zero a
  simp only [Function.mem_support, Set.mem_image_equiv, Finset.mem_coe,
    MvPolynomial.mem_support_iff, mul_ne_zero_iff]
  exact ⟨And.right, fun hc ↦ ⟨hn, hc⟩⟩

/-- The actual polynomial-to-Hardy linear map; each input produces a finitely supported vector. -/
def polynomialHardy (m : ℕ) : KoszulPolynomial m →ₗ[ℂ] HardySpace m where
  toFun p := ⟨fun a ↦ (hardyMonomialNorm a : ℂ) * p.coeff ((hardyExponentEquiv m).symm a), by
    apply Memℓp.of_exponent_ge (q := 0) _ zero_le
    apply memℓp_zero
    change (Function.support (fun a : HardyIndex m ↦
      (hardyMonomialNorm a : ℂ) * p.coeff ((hardyExponentEquiv m).symm a))).Finite
    rw [normalizedCoeff_support]
    exact p.support.finite_toSet.image _⟩
  map_add' p q := by
    apply lp.ext
    funext a
    change _ * (p + q).coeff _ = _ * p.coeff _ + _ * q.coeff _
    simp [mul_add]
  map_smul' c p := by
    apply lp.ext
    funext a
    change _ * (c • p).coeff _ = c * (_ * p.coeff _)
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    ac_rfl

theorem polynomialHardy_apply (p : KoszulPolynomial m) (a : HardyIndex m) :
    polynomialHardy m p a = (hardyMonomialNorm a : ℂ) * p.coeff ((hardyExponentEquiv m).symm a) := rfl

theorem polynomialHardy_support (p : KoszulPolynomial m) :
    Function.support (fun a ↦ polynomialHardy m p a) =
      (hardyExponentEquiv m) '' (p.support : Set (Fin m →₀ ℕ)) :=
  normalizedCoeff_support p

theorem polynomialHardy_injective (m : ℕ) : Function.Injective (polynomialHardy m) := by
  intro p q h
  apply MvPolynomial.ext
  intro α
  have hα := congrArg (fun x : HardySpace m ↦ x (hardyExponentEquiv m α)) h
  have hn : (hardyMonomialNorm (hardyExponentEquiv m α) : ℂ) ≠ 0 := by
    exact_mod_cast hardyMonomialNorm_ne_zero _
  simpa only [polynomialHardy_apply, Equiv.symm_apply_apply, mul_right_inj' hn] using hα

theorem polynomialHardy_monomial (α : Fin m →₀ ℕ) (c : ℂ) :
    polynomialHardy m (MvPolynomial.monomial α c) =
      lp.single 2 (hardyExponentEquiv m α) ((hardyMonomialNorm (hardyExponentEquiv m α) : ℂ) * c) := by
  apply lp.ext
  funext a
  by_cases h : a = hardyExponentEquiv m α
  · subst a
    simp [polynomialHardy_apply]
  · have he : α ≠ (hardyExponentEquiv m).symm a := by
      intro hα
      exact h (by rw [hα, Equiv.apply_symm_apply])
    simp [polynomialHardy_apply, he, lp.single_apply, Pi.single_eq_of_ne h]

/-- Every coordinate line of the Hardy space lies in the image, with explicit preimage. -/
theorem polynomialHardy_single (a : HardyIndex m) (z : ℂ) :
    polynomialHardy m (MvPolynomial.monomial ((hardyExponentEquiv m).symm a)
      (z / (hardyMonomialNorm a : ℂ))) = lp.single 2 a z := by
  have hn : (hardyMonomialNorm a : ℂ) ≠ 0 := by exact_mod_cast hardyMonomialNorm_ne_zero a
  rw [polynomialHardy_monomial, Equiv.apply_symm_apply, ← mul_div_assoc, mul_div_cancel_left₀ _ hn]

/-- Normalized polynomial vectors are dense for the actual square-summable sequence norm. -/
theorem polynomialHardy_denseRange (m : ℕ) : DenseRange (polynomialHardy m) := by
  classical
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
    (Filter.Eventually.of_forall ?_)
  intro s
  change ∑ a ∈ s, lp.single 2 a (x a) ∈ (polynomialHardy m).range
  apply Submodule.sum_mem
  intro a _
  exact ⟨_, polynomialHardy_single a (x a)⟩

/-- Coordinate multiplication on polynomials intertwines with the bounded weighted shift. -/
theorem polynomialHardy_X_mul (j : Fin m) (p : KoszulPolynomial m) :
    polynomialHardy m (MvPolynomial.X j * p) = hardyShift j (polynomialHardy m p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    have he : MvPolynomial.X j * MvPolynomial.monomial α c =
        MvPolynomial.monomial (α + Finsupp.single j 1) c := by
      rw [MvPolynomial.monomial_add_single, pow_one, mul_comm]
    rw [he, polynomialHardy_monomial, polynomialHardy_monomial, hardyShift_single,
      hardyExponentEquiv_add_single, hardyMonomialNorm_raise, Complex.ofReal_mul, mul_assoc]
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq]

end CriticalEmbedding.NewBatch04
