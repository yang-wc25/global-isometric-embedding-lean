module

public import CriticalEmbedding.Correction.Phase1.HermiteOccupationSynthesis
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Finite Hermite span in total degree

In the whitened polynomial variables of TeX 2661–2666, the finite tensor
products of the normalized one-variable Hermite modes through total degree D
span exactly the multivariate polynomials of total degree at most D.
-/

public section
noncomputable section
namespace CriticalEmbedding.Correction.Phase1

open scoped Pointwise
open Polynomial

private theorem normalizedHermite_span (D : ℕ) :
    Submodule.span ℂ (normalizedHermite '' Set.Iic D) = Polynomial.degreeLE ℂ D := by
  have hcut : Set.Iic D = (Finset.range (D+1) : Set ℕ) := by
    rw [Finset.coe_range]
    ext i
    change i ≤ D ↔ i < D+1
    exact Nat.lt_succ_iff.symm
  ext P
  rw [← exists_finiteHermiteSynthesis_iff D P, hcut, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i ↦ c i.1, by simpa [finiteHermiteSynthesis, Polynomial.smul_eq_C_mul] using hc⟩
  · rintro ⟨f, hf⟩
    exact ⟨fun n ↦ f (n, ()), by simpa [finiteHermiteSynthesis, Polynomial.smul_eq_C_mul] using hf⟩

private def powerSequence : Polynomial.Sequence ℂ where
  elems' n := X^n
  degree_eq' n := Polynomial.degree_X_pow n

private theorem power_span (D : ℕ) :
    Submodule.span ℂ ((fun n : ℕ ↦ (X : ℂ[X])^n) '' Set.Iic D) = Polynomial.degreeLE ℂ D := by
  apply powerSequence.span_degreeLE
  intro n _
  change IsUnit (((X : ℂ[X])^n).leadingCoeff)
  simp

variable {ι : Type*} [Fintype ι]

/-- Product of the normalized Hermite polynomials in the individual
coordinate variables. The empty product is the constant vacuum. -/
@[expose] def tensorHermiteMode (a : ι → ℕ) : MvPolynomial ι ℂ :=
  ∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ) (normalizedHermite (a i))

omit [Fintype ι] in
private theorem coordinate_span (i : ι) (D : ℕ) :
    Submodule.span ℂ ((fun n ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ)
        (normalizedHermite n)) '' Set.Iic D) =
      Submodule.span ℂ ((fun n : ℕ ↦ (MvPolynomial.X i : MvPolynomial ι ℂ)^n) '' Set.Iic D) := by
  let L : ℂ[X] →ₗ[ℂ] MvPolynomial ι ℂ := (Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ)).toLinearMap
  have h := congrArg (Submodule.map L) ((normalizedHermite_span D).trans (power_span D).symm)
  simpa [L, Submodule.map_span, Set.image_image] using h

private theorem product_span_le {A : Type*} [CommRing A] [Algebra ℂ A]
    (v w : ι → ℕ → A) (D : ℕ)
    (hw : ∀ i d, v i d ∈ Submodule.span ℂ (w i '' Set.Iic d)) :
    Submodule.span ℂ ((fun a : ι → ℕ ↦ ∏ i, v i (a i)) '' {a | ∑ i, a i ≤ D}) ≤
      Submodule.span ℂ ((fun a : ι → ℕ ↦ ∏ i, w i (a i)) '' {a | ∑ i, a i ≤ D}) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  let S := fun i ↦ w i '' Set.Iic (a i)
  have hbox (t : Finset ι) : (∏ i ∈ t, v i (a i)) ∈ Submodule.span ℂ (∏ i ∈ t, S i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact Submodule.subset_span (show (1:A) ∈ (1:Set A) from rfl)
    | @insert i t hi ht =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ← Submodule.span_mul_span]
      exact Submodule.mul_mem_mul (hw i (a i)) ht
  refine Submodule.span_mono ?_ (hbox Finset.univ)
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod S x).mp hx
  change ∀ i, ∃ n, n ≤ a i ∧ w i n = g i at hg
  choose b hb hbg using hg
  exact ⟨b, (Finset.sum_le_sum (fun i _ ↦ hb i)).trans ha, Finset.prod_congr rfl (fun i _ ↦ hbg i)⟩

private theorem product_coordinate_powers (d : ι →₀ ℕ) : (∏ i, (MvPolynomial.X i : MvPolynomial ι ℂ) ^ d i) =
      MvPolynomial.monomial d (1:ℂ) := by
  rw [← Finsupp.prod_fintype d (fun i n ↦ (MvPolynomial.X i : MvPolynomial ι ℂ)^n)
      (fun _ ↦ pow_zero _)]
  exact MvPolynomial.prod_X_pow_eq_monomial

private theorem tensor_monomial_set (D : ℕ) :
    ((fun a : ι → ℕ ↦ ∏ i, (MvPolynomial.X i : MvPolynomial ι ℂ) ^ a i) ''
      {a | ∑ i, a i ≤ D}) =
    ((fun d : ι →₀ ℕ ↦ MvPolynomial.monomial d (1:ℂ)) '' {d | (d.sum fun _ n ↦ n) ≤ D}) := by
  have hd (d : ι →₀ ℕ) : (d.sum fun _ n ↦ n) = ∑ i, d i :=
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    let d : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    exact ⟨d, (hd d).trans_le ha, (product_coordinate_powers d).symm⟩
  · rintro ⟨d, hdD, rfl⟩
    exact ⟨fun i ↦ d i, (hd d).symm.trans_le hdD, product_coordinate_powers d⟩

/-- For any finite coordinate index and any total-degree cutoff, the true
tensor Hermite modes span precisely the polynomial space with that cutoff. -/
theorem tensorHermiteMode_span_totalDegree (D : ℕ) :
    Submodule.span ℂ (tensorHermiteMode (ι := ι) '' {a | ∑ i, a i ≤ D}) =
      MvPolynomial.restrictTotalDegree ι ℂ D := by
  let V := fun (i : ι) (n : ℕ) ↦ Polynomial.aeval (MvPolynomial.X i : MvPolynomial ι ℂ)
    (normalizedHermite n)
  let W := fun (i : ι) (n : ℕ) ↦ (MvPolynomial.X i : MvPolynomial ι ℂ)^n
  have hs (i : ι) (d : ℕ) : Submodule.span ℂ (V i '' Set.Iic d) =
      Submodule.span ℂ (W i '' Set.Iic d) := coordinate_span i d
  have hVW (i : ι) (d : ℕ) : V i d ∈ Submodule.span ℂ (W i '' Set.Iic d) := by
    rw [← hs]
    exact Submodule.subset_span ⟨d, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hWV (i : ι) (d : ℕ) : W i d ∈ Submodule.span ℂ (V i '' Set.Iic d) := by
    rw [hs]
    exact Submodule.subset_span ⟨d, Set.mem_Iic.mpr le_rfl, rfl⟩
  calc
    _ = Submodule.span ℂ ((fun a : ι → ℕ ↦ ∏ i, W i (a i)) '' {a | ∑ i, a i ≤ D}) :=
      le_antisymm (product_span_le V W D hVW) (product_span_le W V D hWV)
    _ = _ := by
      dsimp [W]
      rw [tensor_monomial_set, MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span]

/-- Every finite total-degree family has unique coefficients. -/
theorem tensorHermiteMode_linearIndependent_cutoff (D : ℕ) :
    LinearIndependent ℂ (fun a : {a : ι → ℕ | ∑ i, a i ≤ D} ↦ tensorHermiteMode a.val) := by
  classical
  let T := {a : ι → ℕ | ∑ i, a i ≤ D}
  have hfin : T.Finite := by
    refine (Set.Finite.pi' (fun _ : ι ↦ Set.finite_le_nat D)).subset ?_
    intro a ha i
    exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha
  let _ : Fintype T := hfin.fintype
  let key := fun a : T ↦ Finsupp.equivFunOnFinite.symm a.val
  have hk : Function.Injective key := Finsupp.equivFunOnFinite.symm.injective.comp Subtype.val_injective
  let powFam := fun (a : ι → ℕ) ↦ ∏ i, (MvPolynomial.X i : MvPolynomial ι ℂ)^a i
  have heq : (fun a : T ↦ powFam a.val) = (MvPolynomial.basisMonomials ι ℂ) ∘ key := by
    funext a
    exact product_coordinate_powers (key a)
  have hLI : LinearIndependent ℂ (fun a : T ↦ powFam a.val) := by
    rw [heq]
    exact (MvPolynomial.basisMonomials ι ℂ).linearIndependent.comp _ hk
  have hs : Submodule.span ℂ (Set.range (fun a : T ↦ tensorHermiteMode a.val)) =
      Submodule.span ℂ (Set.range (fun a : T ↦ powFam a.val)) := by
    rw [← Set.image_eq_range, ← Set.image_eq_range, tensorHermiteMode_span_totalDegree]
    dsimp [powFam, T]
    rw [tensor_monomial_set, MvPolynomial.restrictTotalDegree, MvPolynomial.restrictSupport_eq_span]
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card T = Module.finrank ℂ (Submodule.span ℂ (Set.range (fun a : T ↦ tensorHermiteMode a.val)))
  rw [hs]
  exact linearIndependent_iff_card_eq_finrank_span.mp hLI

/-- Algebraic linear independence of all normalized tensor modes follows by
putting each finite coefficient relation into its own total-degree cutoff. -/
theorem tensorHermiteMode_linearIndependent :
    LinearIndependent ℂ (tensorHermiteMode (ι := ι)) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro t
  let D := t.sup (fun a ↦ ∑ i, a i)
  let j : t → {a : ι → ℕ | ∑ i, a i ≤ D} := fun a ↦ ⟨a.val, Finset.le_sup (f := fun b : ι → ℕ ↦ ∑ i, b i) a.prop⟩
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext (congrArg (fun b : {a : ι → ℕ | ∑ i, a i ≤ D} ↦ b.val) h)
  exact (tensorHermiteMode_linearIndependent_cutoff D).comp j hj

#print axioms tensorHermiteMode_span_totalDegree
#print axioms tensorHermiteMode_linearIndependent_cutoff
#print axioms tensorHermiteMode_linearIndependent

end CriticalEmbedding.Correction.Phase1
