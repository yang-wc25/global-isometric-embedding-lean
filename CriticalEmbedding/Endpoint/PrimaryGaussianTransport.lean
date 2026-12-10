import CriticalEmbedding.SignedPencils.P04.PhysicalGaussianTransport
import CriticalEmbedding.NewBatch06.FixedMaterialDivisorReserve
import CriticalEmbedding.Endpoint.GaussianPacketBounds
import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages
import GlobalEmbedding.Paper.IncrementsGramLinearizedMetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The two polynomial equations of the Gaussian primary

The two Gaussian annihilators act in the actual whitened directions of the
reference pencil. The finite curl inverse fixes the adjoint unknown. A pair
of linear coordinates dual to those same directions then integrates the
corrected rows in the original polynomial ring. All inverses in the
primitive are positive integers or the determinant of the two-column Gram.
-/
noncomputable section
open MvPolynomial Set Filter
open scoped BigOperators Matrix ComplexOrder Topology
namespace CriticalEmbedding.Endpoint
namespace PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

variable {«ι» : Type*} [Fintype «ι»]
private abbrev Pol («ι» : Type*) := MvPolynomial «ι» ℂ

/-- One horizontal derivative of the actual Gaussian polynomial. -/
theorem directional_mul (m : ℝ) (a : «ι» → ℂ) (f g : Pol «ι») :
    gaussianPolynomialDerivative m a (f*g) =
      gaussianPolynomialDerivative m a f * g + f * gaussianPolynomialDerivative m a g := by
  have h : polynomialRowDerivative a (f*g) =
      polynomialRowDerivative a f * g + f * polynomialRowDerivative a g := by
    simp only [polynomialRowDerivative, pderiv_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (Real.sqrt (2*m) : ℂ) • polynomialRowDerivative a (f*g) = _
  rw [h]
  change _ = ((Real.sqrt (2*m) : ℂ) • polynomialRowDerivative a f) * g +
    f * ((Real.sqrt (2*m) : ℂ) • polynomialRowDerivative a g)
  simp only [MvPolynomial.smul_eq_C_mul]
  ring

private theorem directional_one (m : ℝ) (a : «ι» → ℂ) :
    gaussianPolynomialDerivative m a (1 : Pol «ι») = 0 := by
  change (Real.sqrt (2*m) : ℂ) • (∑ i, C (a i) * pderiv i (1 : Pol «ι»)) = _
  simp [pderiv_one]

private theorem directional_pow (m : ℝ) (a : «ι» → ℂ) (u : Pol «ι») (k : ℕ) :
    gaussianPolynomialDerivative m a (u^(k+1)) =
      (k+1 : ℂ) • (u^k * gaussianPolynomialDerivative m a u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ u (k+1), directional_mul, ih]
    simp only [Nat.cast_succ, MvPolynomial.smul_eq_C_mul, map_add, map_one, pow_succ]
    ring

/-- The degree filtration, expressed on the actual coefficients. This
form includes the constant and the zero polynomial without exceptions. -/
private def Below (f : Pol «ι») (N : ℕ) : Prop :=
  ∀ a : «ι» →₀ ℕ, N < ∑ i, a i → f.coeff a = 0

private theorem below_iff (f : Pol «ι») (N : ℕ) : Below f N ↔ f.totalDegree ≤ N := by
  classical
  constructor
  · intro h
    apply Finset.sup_le
    intro a ha
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact le_of_not_gt fun hn => (mem_support_iff.mp ha) (h a hn)
  · intro h a ha
    by_contra hn
    have h' := (le_totalDegree (mem_support_iff.mpr hn)).trans h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h'
    omega

private theorem directional_coeff (m : ℝ) (a : «ι» → ℂ) (f : Pol «ι») (e : «ι» →₀ ℕ) :
    (gaussianPolynomialDerivative m a f).coeff e =
      (Real.sqrt (2*m) : ℂ) * (∑ i, a i * (f.coeff (e + Finsupp.single i 1) * (e i + 1))) := by
  change ((Real.sqrt (2*m) : ℂ) • (∑ i, C (a i) * pderiv i f)).coeff e = _
  simp only [MvPolynomial.smul_eq_C_mul, coeff_C_mul, coeff_sum, coeff_pderiv]

private theorem sum_exponent_succ [DecidableEq «ι»] (e : «ι» →₀ ℕ) (i : «ι») :
    (∑ j : «ι», (e + Finsupp.single i 1 : «ι» →₀ ℕ) j) = (∑ j, e j) + 1 := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

private theorem directional_below (m : ℝ) (a : «ι» → ℂ) {f : Pol «ι»} {N : ℕ}
    (hf : Below f (N+1)) : Below (gaussianPolynomialDerivative m a f) N := by
  classical
  intro e he
  rw [directional_coeff]
  suffices (∑ i, a i * (f.coeff (e + Finsupp.single i 1) * (e i + 1))) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro i _
  rw [hf (e + Finsupp.single i 1) (by rw [sum_exponent_succ]; omega)]
  simp

private theorem directional_constant (m : ℝ) (a : «ι» → ℂ) {f : Pol «ι»}
    (hf : Below f 0) : gaussianPolynomialDerivative m a f = 0 := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [directional_coeff]
  suffices (∑ i, a i * (f.coeff (e + Finsupp.single i 1) * (e i + 1))) = 0 by
    rw [this, mul_zero] <;> rfl
  apply Finset.sum_eq_zero
  intro i _
  rw [hf (e + Finsupp.single i 1) (by rw [sum_exponent_succ]; omega)]
  simp

/-- Finite integration by parts in a slice coordinate. The recursion is
linear in the input and does not test a coefficient, choose a monomial,
or choose an eigenvector. Its depth may be fixed before the forcing. -/
def slicePrimitive (T : Module.End ℂ (Pol «ι»)) (u : Pol «ι») :
    ℕ → ℕ → Pol «ι» → Pol «ι»
  | 0, _, _ => 0
  | n+1, k, f => (k+1 : ℂ)⁻¹ •
      (u^(k+1)*f - slicePrimitive T u n (k+1) (T f))

theorem slice_zero (T : Module.End ℂ (Pol «ι»)) (u : Pol «ι») (n k : ℕ) :
    slicePrimitive T u n k 0 = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [slicePrimitive, ih]

private theorem directional_slice_step (m : ℝ) (a : «ι» → ℂ) {u : Pol «ι»}
    (hu : gaussianPolynomialDerivative m a u = 1) (n k : ℕ) (f : Pol «ι»)
    (hrec : gaussianPolynomialDerivative m a
        (slicePrimitive (gaussianPolynomialDerivative m a) u n (k+1)
          (gaussianPolynomialDerivative m a f)) =
        u^(k+1) * gaussianPolynomialDerivative m a f) :
    gaussianPolynomialDerivative m a (slicePrimitive (gaussianPolynomialDerivative m a) u
        (n+1) k f) = u^k*f := by
  rw [slicePrimitive, map_smul, map_sub, directional_mul, directional_pow, hu, mul_one, hrec,
    add_sub_cancel_right, smul_mul_assoc, smul_smul]
  have hn : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [inv_mul_cancel₀ hn, one_smul]

/-- Exact right inverse at depth one more than the degree. -/
theorem directional_slice (m : ℝ) (a : «ι» → ℂ) {u : Pol «ι»}
    (hu : gaussianPolynomialDerivative m a u = 1) (N k : ℕ) (f : Pol «ι»)
    (hf : f.totalDegree ≤ N) :
    gaussianPolynomialDerivative m a (slicePrimitive (gaussianPolynomialDerivative m a) u
        (N+1) k f) = u^k*f := by
  induction N generalizing k f with
  | zero =>
    apply directional_slice_step m a hu
    rw [directional_constant m a ((below_iff f 0).2 hf)]
    simp [slicePrimitive]
  | succ N ih =>
    apply directional_slice_step m a hu
    exact ih (k+1) _ ((below_iff _ N).1 (directional_below m a ((below_iff _ _).2 hf)))

/-- A transverse derivative passes through the very same primitive when
it annihilates the slice coordinate. -/
theorem directional_slice_commute (m : ℝ) (a b : «ι» → ℂ) {u : Pol «ι»}
    (hu : gaussianPolynomialDerivative m b u = 0) (N k : ℕ) (f : Pol «ι») :
    gaussianPolynomialDerivative m b
        (slicePrimitive (gaussianPolynomialDerivative m a) u N k f) =
      slicePrimitive (gaussianPolynomialDerivative m a) u N k
        (gaussianPolynomialDerivative m b f) := by
  induction N generalizing k f with
  | zero => exact map_zero _
  | succ N ih =>
    simp only [slicePrimitive, map_smul, map_sub, directional_mul, directional_pow, hu,
      mul_zero, smul_zero, zero_mul, zero_add, ih,
      gaussianPolynomialDerivative_commute m b a f]

private theorem degree_smul (c : ℂ) (f : Pol «ι») : (c • f).totalDegree ≤ f.totalDegree := by
  rw [MvPolynomial.smul_eq_C_mul]
  simpa only [totalDegree_C, zero_add] using totalDegree_mul (C c) f

private theorem degree_sub (f g : Pol «ι») :
    (f-g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have hneg : (-g).totalDegree ≤ g.totalDegree := by
    simpa only [neg_one_smul] using degree_smul (-1 : ℂ) g
  rw [sub_eq_add_neg]
  exact (totalDegree_add f (-g)).trans (max_le_max_left _ hneg)

/-- The primitive raises the degree by only one, including both the
correction for the other row and all integration-by-parts terms. -/
theorem slice_degree (m : ℝ) (a : «ι» → ℂ) (u : Pol «ι»)
    (hu : u.totalDegree ≤ 1) (N k : ℕ) (f : Pol «ι») («D» : ℕ)
    (hf : f.totalDegree ≤ «D») :
    (slicePrimitive (gaussianPolynomialDerivative m a) u N k f).totalDegree ≤ k+1+«D» := by
  induction N generalizing k f «D» with
  | zero => simp [slicePrimitive]
  | succ N ih =>
    unfold slicePrimitive
    apply (degree_smul _ _).trans
    apply (degree_sub _ _).trans
    apply max_le
    · have hpow := (totalDegree_pow u (k+1)).trans
          (Nat.mul_le_mul_left (k+1) hu)
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (by simpa using hpow) hf)
    · cases «D» with
      | zero =>
        rw [directional_constant m a ((below_iff f 0).2 hf), slice_zero]
        simp
      | succ «D» =>
        have hg := (below_iff _ «D»).1 (directional_below m a ((below_iff _ _).2 hf))
        exact (ih (k+1) _ «D» hg).trans (by omega)

private def linearCoordinate (l : «ι» → ℂ) : Pol «ι» := ∑ i, C (l i) * X i

private theorem linearCoordinate_degree (l : «ι» → ℂ) : (linearCoordinate l).totalDegree ≤ 1 := by
  classical
  have h (s : Finset «ι») : (∑ i ∈ s, C (l i) * X i : Pol «ι»).totalDegree ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply (totalDegree_add _ _).trans (max_le _ ih)
      simpa only [totalDegree_C, totalDegree_X, zero_add] using
        totalDegree_mul (C (l i) : Pol «ι») (X i)
  exact h Finset.univ

private theorem pderiv_coordinate [DecidableEq «ι»] (l : «ι» → ℂ) (i : «ι») :
    pderiv i (linearCoordinate l) = C (l i) := by
  classical
  simp [linearCoordinate, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite]

/-- The coordinates dual to the two whitened Gaussian rows incorporate
the same factor √(2m) as their physical annihilators. -/
def sliceCoordinate (m : ℝ) (L : Matrix (Fin 2) «ι» ℂ) (j : Fin 2) : Pol «ι» :=
  (Real.sqrt (2*m) : ℂ)⁻¹ • linearCoordinate (L j)

theorem sliceCoordinate_degree (m : ℝ) (L : Matrix (Fin 2) «ι» ℂ) (j : Fin 2) :
    (sliceCoordinate m L j).totalDegree ≤ 1 :=
  (degree_smul _ _).trans (linearCoordinate_degree _)

theorem directional_sliceCoordinate [DecidableEq «ι»] (m : ℝ) (hm : 0 < m)
    (W : Matrix «ι» (Fin 2) ℂ) (L : Matrix (Fin 2) «ι» ℂ) (hL : L * W = 1)
    (j k : Fin 2) :
    gaussianPolynomialDerivative m (W.col k) (sliceCoordinate m L j) =
      if j = k then 1 else 0 := by
  have hs : (Real.sqrt (2*m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
  unfold sliceCoordinate
  rw [map_smul]
  change (Real.sqrt (2*m) : ℂ)⁻¹ • ((Real.sqrt (2*m) : ℂ) •
    (∑ i, C (W i k) * pderiv i (linearCoordinate (L j)))) = _
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  simp only [pderiv_coordinate]
  have hjk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j k) hL
  change (∑ i, L j i * W i k) = (1 : Matrix (Fin 2) (Fin 2) ℂ) j k at hjk
  calc
    _ = C (∑ i, L j i * W i k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, mul_comm]
    _ = _ := by
      rw [hjk]
      by_cases eq : j = k <;> simp [Matrix.one_apply, eq]

/-- A primitive for a pair of compatible physical rows. A single degree
bound works for both forcings and all chosen coordinates. -/
theorem compatible_two_row_primitive [DecidableEq «ι»] (m : ℝ) (hm : 0 < m)
    (W : Matrix «ι» (Fin 2) ℂ) (L : Matrix (Fin 2) «ι» ℂ) (hL : L * W = 1)
    (g₁ g₂ : Pol «ι») («D» : ℕ) (h₁ : g₁.totalDegree ≤ «D») (h₂ : g₂.totalDegree ≤ «D»)
    (compat : gaussianPolynomialDerivative m (W.col 0) g₂ =
      gaussianPolynomialDerivative m (W.col 1) g₁) :
    ∃ A : Pol «ι», A.totalDegree ≤ «D»+1 ∧
      gaussianPolynomialDerivative m (W.col 0) A = g₁ ∧
      gaussianPolynomialDerivative m (W.col 1) A = g₂ := by
  let r := W.col 0
  let s := W.col 1
  let u := sliceCoordinate m L 0
  let v := sliceCoordinate m L 1
  have hr : gaussianPolynomialDerivative m r u = 1 := by
    simpa [r, u] using directional_sliceCoordinate m hm W L hL 0 0
  have hs : gaussianPolynomialDerivative m s v = 1 := by
    simpa [s, v] using directional_sliceCoordinate m hm W L hL 1 1
  have ht : gaussianPolynomialDerivative m r v = 0 := by
    simpa [r, v] using directional_sliceCoordinate m hm W L hL 1 0
  let A := slicePrimitive (gaussianPolynomialDerivative m r) u («D»+1) 0 g₁
  have hA : gaussianPolynomialDerivative m r A = g₁ := by
    simpa [A] using directional_slice m r hr «D» 0 g₁ h₁
  have dA : A.totalDegree ≤ «D»+1 := by
    simpa [A, Nat.add_comm] using slice_degree m r u (sliceCoordinate_degree m L 0) («D»+1) 0 g₁ «D» h₁
  let f := g₂ - gaussianPolynomialDerivative m s A
  have closed : gaussianPolynomialDerivative m r f = 0 := by
    dsimp only [f]
    rw [map_sub, gaussianPolynomialDerivative_commute m r s A, hA, compat, sub_self]
  have df : f.totalDegree ≤ «D» := (degree_sub _ _).trans (max_le h₂
    ((below_iff _ «D»).1 (directional_below m s ((below_iff _ _).2 dA))))
  let B := slicePrimitive (gaussianPolynomialDerivative m s) v («D»+1) 0 f
  have hB : gaussianPolynomialDerivative m s B = f := by
    simpa [B] using directional_slice m s hs «D» 0 f df
  have hBr : gaussianPolynomialDerivative m r B = 0 := by
    change gaussianPolynomialDerivative m r (slicePrimitive _ v _ _ f) = 0
    rw [directional_slice_commute m s r ht, closed, slice_zero]
  have dB : B.totalDegree ≤ «D»+1 := by
    simpa [B, Nat.add_comm] using slice_degree m s v (sliceCoordinate_degree m L 1) («D»+1) 0 f «D» df
  refine ⟨A+B, (totalDegree_add A B).trans (max_le dA dB), ?_, ?_⟩
  · change gaussianPolynomialDerivative m r (A+B) = _
    rw [map_add, hA, hBr, add_zero]
  · change gaussianPolynomialDerivative m s (A+B) = _
    rw [map_add, hB]
    dsimp only [f]
    abel

/-- The two coordinate rows can be read off the original positive Gram
after the physical unitary change of frame. -/
theorem eigenframe_dual_rows [DecidableEq «ι»] (U : Matrix «ι» (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) :
    let V : Matrix «ι» «ι» ℂ := (twoColumnOperator_isHermitian U).eigenvectorUnitary
    let W := Vᴴ * U
    ((twoColumnGram U)⁻¹ * Wᴴ) * W = 1 := by
  intro V W
  have vunit : V * Vᴴ = 1 :=
    Unitary.coe_mul_star_self (twoColumnOperator_isHermitian U).eigenvectorUnitary
  have hw : Wᴴ * W = twoColumnGram U := by
    change (Vᴴ * U)ᴴ * (Vᴴ * U) = Uᴴ * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V Vᴴ U, vunit, Matrix.one_mul]
  have hu : IsUnit (twoColumnGram U).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd := gramDet_pos_of_posDef U hG
    simpa only [gramDet, hz, Complex.zero_re, lt_self_iff_false] using hd
  rw [Matrix.mul_assoc, hw, Matrix.nonsing_inv_mul _ hu]

private theorem pderiv_le (i : «ι») (f : Pol «ι») : (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  apply (below_iff _ _).1
  intro e he
  rw [coeff_pderiv, ((below_iff f f.totalDegree).2 le_rfl) (e+Finsupp.single i 1)
    (by rw [sum_exponent_succ]; omega), zero_mul]

private theorem adjoint_degree (m : ℝ) (r : «ι» → ℂ) (f : Pol «ι») :
    (gaussianPolynomialAdjoint m r f).totalDegree ≤ f.totalDegree+1 := by
  change ((Real.sqrt (2*m) : ℂ) • (∑ i, C (star (r i)) * polynomialCreation i f)).totalDegree ≤ _
  apply (degree_smul _ _).trans
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (degree_sub _ _).trans (max_le _ _)
  · simpa [Nat.add_comm] using totalDegree_mul (X i : Pol «ι») f
  · exact (pderiv_le i f).trans (by omega)

/-- The actual Hermite inverse and the corrected primitive solve both
original equations with the prescribed finite degree. The second unknown
is the explicit diagonal inverse evaluated on the very same curl. -/
theorem finite_two_row_transport [DecidableEq «ι»] (U : Matrix «ι» (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) («D» : ℕ) (m : ℝ) (hm : 0 < m) :
    let hK := twoColumnOperator_isHermitian U
    let V : Matrix «ι» «ι» ℂ := hK.eigenvectorUnitary
    let W := Vᴴ * U
    let eigen := fun i => (hK.eigenvalues i : ℂ)
    (∀ a : «ι» → ℕ, (∑ i, a i) ≤ «D» → ∑ i, eigen i * ((a i : ℂ)+1) ≠ 0) →
    ∀ g₁ g₂ : Pol «ι», g₁.totalDegree ≤ «D»+1 → g₂.totalDegree ≤ «D»+1 →
    ∃ hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
         gaussianPolynomialDerivative m (W.col 1) g₁ ∈ restrictTotalDegree «ι» ℂ «D»,
      let Y := (finiteDiagonalCurlInverse «D» m eigen ⟨_, hd⟩).val
      ∃ A : Pol «ι», Y.totalDegree ≤ «D» ∧ A.totalDegree ≤ «D»+2 ∧
        gaussianPolynomialDerivative m (W.col 0) A - gaussianPolynomialAdjoint m (W.col 0) Y = g₁ ∧
        gaussianPolynomialDerivative m (W.col 1) A - gaussianPolynomialAdjoint m (W.col 1) Y = g₂ := by
  intro hK V W eigen nonzero g₁ g₂ dg₁ dg₂
  have dec₁ := (below_iff _ «D»).1 (directional_below m (W.col 1) ((below_iff _ _).2 dg₁))
  have dec₂ := (below_iff _ «D»).1 (directional_below m (W.col 0) ((below_iff _ _).2 dg₂))
  have hd := (mem_restrictTotalDegree _ «D» _).2 ((degree_sub _ _).trans (max_le dec₂ dec₁))
  refine ⟨hd, ?_⟩
  let Y := (finiteDiagonalCurlInverse «D» m eigen ⟨_, hd⟩).val
  have dY : Y.totalDegree ≤ «D» := (mem_restrictTotalDegree _ «D» _).1
    (finiteDiagonalCurlInverse «D» m eigen ⟨_, hd⟩).prop
  have hdiag (i j : «ι») : polynomialCurlMatrix (W.col 0) (W.col 1) i j =
      if i = j then eigen i else 0 := by
    rw [show polynomialCurlMatrix (W.col 0) (W.col 1) = Matrix.diagonal eigen from
      polynomialCurlMatrix_in_eigenframe U]
    by_cases eq : i=j <;> simp [Matrix.diagonal, eq]
  have hcompat := finiteDiagonalCurlInverse_corrected_rows «D» m hm (W.col 0) (W.col 1) eigen
    hdiag nonzero g₁ g₂ hd
  have drow (r : «ι» → ℂ) {g : Pol «ι»} (dg : g.totalDegree ≤ «D»+1) :
      (g + gaussianPolynomialAdjoint m r Y).totalDegree ≤ «D»+1 :=
    (totalDegree_add _ _).trans (max_le dg ((adjoint_degree m r Y).trans (Nat.add_le_add_right dY 1)))
  obtain ⟨A, dA, hA₁, hA₂⟩ := compatible_two_row_primitive m hm W
    ((twoColumnGram U)⁻¹ * Wᴴ) (eigenframe_dual_rows U hG)
    (g₁ + gaussianPolynomialAdjoint m (W.col 0) Y)
    (g₂ + gaussianPolynomialAdjoint m (W.col 1) Y) («D»+1) (drow _ dg₁) (drow _ dg₂) hcompat
  exact ⟨A, dY, dA, by rw [hA₁, add_sub_cancel_right], by rw [hA₂, add_sub_cancel_right]⟩

/-- At the elected physical center, the same Hessian that interpolates
the original position and covector rows gives the two Gaussian unknowns
at every chosen finite degree. -/
theorem exists_physical_two_row_transport [DecidableEq «ι»] (X F : Matrix «ι» (Fin 2) ℂ)
    (hΩ : phaseCompatibilityMatrix X F = 0) (hT : (phaseRowGram X F).PosDef)
    (hirr : Irrational (spectralPlus (phaseRowGram X F 0 1).im (phaseRowGram X F).det.re /
      |spectralMinus (phaseRowGram X F 0 1).im (phaseRowGram X F).det.re|)) :
    ∃ H : Matrix «ι» «ι» ℂ, H.transpose = H ∧ H * X = F ∧ (phaseImaginaryWeight H).PosDef ∧
      let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
      let hK := twoColumnOperator_isHermitian U
      let V : Matrix «ι» «ι» ℂ := hK.eigenvectorUnitary
      let W := Vᴴ * U
      let eigen := fun i => (hK.eigenvalues i : ℂ)
      twoColumnGram U = phaseRowGram X F ∧
      ∀ («D» : ℕ) (m : ℝ), 0 < m → ∀ g₁ g₂ : Pol «ι»,
        g₁.totalDegree ≤ «D»+1 → g₂.totalDegree ≤ «D»+1 →
        ∃ hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
            gaussianPolynomialDerivative m (W.col 1) g₁ ∈ restrictTotalDegree «ι» ℂ «D»,
          let Y := (finiteDiagonalCurlInverse «D» m eigen ⟨_, hd⟩).val
          ∃ A : Pol «ι», Y.totalDegree ≤ «D» ∧ A.totalDegree ≤ «D»+2 ∧
            gaussianPolynomialDerivative m (W.col 0) A - gaussianPolynomialAdjoint m (W.col 0) Y = g₁ ∧
            gaussianPolynomialDerivative m (W.col 1) A - gaussianPolynomialAdjoint m (W.col 1) Y = g₂ := by
  obtain ⟨H, sym, interp, pos⟩ := exists_physical_hessian X F hT hΩ
  refine ⟨H, sym, interp, pos, ?_⟩
  let U := sqrtWeightedColumns (phaseImaginaryWeight H) X
  have gram : twoColumnGram U = phaseRowGram X F :=
    sqrtWeightedColumns_gram_eq_phaseRowGram H X F sym interp pos.posSemidef
  have hG : (twoColumnGram U).PosDef := gram.symm ▸ hT
  have hi : Irrational (spectralPlus (gramCross U) (gramDet U) /
      |spectralMinus (gramCross U) (gramDet U)|) := by
    simpa only [gramCross, gramDet, gram] using hirr
  refine ⟨gram, ?_⟩
  intro «D» m hm
  apply finite_two_row_transport U hG «D» m hm
  exact fun a _ => physical_shifted_eigenvalue_sum_ne_zero U hG hi a

/-- Retain a single angular thickness about a compact set of material
centers. The true central lower bound may be the shifted-divisor price
from the elected quadratic surd. The surrounding points only have to
stay in this finite window. -/
theorem compact_shifted_divisor_patch {Z : Type*} [PseudoMetricSpace Z]
    (K : Set Z) (compact : IsCompact K) (p q : Z → ℝ)
    (pc : ∀ z ∈ K, ContinuousAt p z) (qc : ∀ z ∈ K, ContinuousAt q z)
    (fee : ℝ) (paid : 0 < fee)
    (center : ∀ z ∈ K, ∀ u v : ℕ,
      fee / ((u : ℝ)+1)^2 ≤ |((u : ℝ)+1)*p z + ((v : ℝ)+1)*q z|)
    (N : ℕ) :
    ∃ radius floor : ℝ, 0 < radius ∧ 0 < floor ∧
      ∀ z ∈ Metric.cthickening radius K, ∀ u ≤ N, ∀ v ≤ N,
        floor < |((u : ℝ)+1)*p z + ((v : ℝ)+1)*q z| := by
  let floor := (fee / ((N : ℝ)+1)^2) / 2
  let good : Set Z := {z | ∀ u v : Fin (N+1),
    floor < |((u.val : ℝ)+1)*p z + ((v.val : ℝ)+1)*q z|}
  have hf : 0 < floor := by dsimp [floor]; positivity
  have inside : K ⊆ interior good := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ t in 𝓝 z, ∀ u v : Fin (N+1),
      floor < |((u.val : ℝ)+1)*p t + ((v.val : ℝ)+1)*q t|
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro v
    have base := center z hz u.val v.val
    have uN : (u.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ u.isLt
    have den : ((u.val : ℝ)+1)^2 ≤ ((N : ℝ)+1)^2 := by gcongr
    have small : fee / ((N : ℝ)+1)^2 ≤ fee / ((u.val : ℝ)+1)^2 :=
      div_le_div_of_nonneg_left paid.le (by positivity) den
    have strict : floor < |((u.val : ℝ)+1)*p z + ((v.val : ℝ)+1)*q z| := by
      dsimp only [floor] at hf ⊢
      linarith
    have cont : ContinuousAt (fun t => |((u.val : ℝ)+1)*p t + ((v.val : ℝ)+1)*q t|) z :=
      ((continuousAt_const.mul (pc z hz)).add (continuousAt_const.mul (qc z hz))).abs
    exact cont.eventually (lt_mem_nhds strict)
  obtain ⟨radius, pos, window⟩ := compact.exists_cthickening_subset_open isOpen_interior inside
  refine ⟨radius, floor, pos, hf, ?_⟩
  intro z hz u hu v hv
  exact interior_subset (window hz) ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩

/-- Count the two nonzero signed branches in an actual shifted
occupation. Multiplicities and the vacuum shifts are included. -/
theorem shifted_occupation_eq [DecidableEq «ι»] (U : Matrix «ι» (Fin 2) ℂ)
    (hG : (twoColumnGram U).PosDef) («D» : ℕ) (a : «ι» → ℕ) (ha : (∑ i, a i) ≤ «D») :
    let eigen := (twoColumnOperator_isHermitian U).eigenvalues
    let p := spectralPlus (gramCross U) (gramDet U)
    let q := spectralMinus (gramCross U) (gramDet U)
    ∃ u ≤ «D»+Fintype.card «ι», ∃ v ≤ «D»+Fintype.card «ι»,
      (∑ i, eigen i * ((a i : ℝ)+1)) = ((u : ℝ)+1)*p + ((v : ℝ)+1)*q := by
  classical
  intro eigen p q
  obtain ⟨hp, hq, hip, hiq, _, _⟩ := signed_gram_eigenvalues U hG
  change 0 < p at hp
  change q < 0 at hq
  have pq : p ≠ q := (hq.trans hp).ne'
  have spectrumEq := (twoColumnOperator_isHermitian U).spectrum_eq_image_range
  rw [spectrumEq] at hip hiq
  obtain ⟨_, ⟨ip, rfl⟩, ep⟩ := hip
  obtain ⟨_, ⟨iq, rfl⟩, eqn⟩ := hiq
  have heP : eigen ip = p := Complex.ofReal_injective ep
  have heQ : eigen iq = q := Complex.ofReal_injective eqn
  have branch (i : «ι») : eigen i = 0 ∨ eigen i = p ∨ eigen i = q := by
    by_cases h : eigen i = 0
    · exact Or.inl h
    have inSpectrum : (eigen i : ℂ) ∈ spectrum ℂ (twoColumnOperator U) := by
      rw [spectrumEq]
      exact ⟨eigen i, ⟨i, rfl⟩, rfl⟩
    rcases (mem_spectrum_iff_signed_gram_roots U hG (Complex.ofReal_ne_zero.mpr h)).1 inSpectrum with h'|h'
    · exact Or.inr (Or.inl (Complex.ofReal_injective h'))
    · exact Or.inr (Or.inr (Complex.ofReal_injective h'))
  let count (r : ℝ) := ∑ i, if eigen i = r then a i+1 else 0
  have nonzero (r : ℝ) (i : «ι») (hi : eigen i = r) : 0 < count r := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨i, Finset.mem_univ _, by simp [hi]⟩
  have bound (r : ℝ) : count r ≤ «D»+Fintype.card «ι» := calc
    _ ≤ ∑ i, (a i+1) := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = (∑ i, a i)+Fintype.card «ι» := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right ha _
  have hsum : (∑ i, eigen i * ((a i : ℝ)+1)) = (count p : ℝ)*p+(count q : ℝ)*q := by
    dsimp only [count]
    simp only [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases branch i with h|h|h
    · simp [h, hp.ne, hq.ne']
    · simp [h, pq, mul_comm]
    · simp [h, Ne.symm pq, mul_comm]
  have pred_eq (r : ℝ) (hr : 0 < count r) : (((count r - 1 : ℕ) : ℝ)+1) = (count r : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hr
  refine ⟨count p-1, (Nat.sub_le ..).trans (bound p), count q-1, (Nat.sub_le ..).trans (bound q), ?_⟩
  rw [pred_eq p (nonzero p ip heP), pred_eq q (nonzero q iq heQ)]
  exact hsum

/-- A whole buffered angular patch serves the same finite inverse and
primitive. No irrationality assumption is made at the later sampled
nodes. The floor bounds every occupied denominator there. -/
theorem compact_physical_two_row_transport [DecidableEq «ι»] {Z : Type*} [PseudoMetricSpace Z]
    (K : Set Z) (compact : IsCompact K) (U : Z → Matrix «ι» (Fin 2) ℂ)
    («D» : ℕ) (fee : ℝ) (paid : 0 < fee) :
    let p := fun z => spectralPlus (gramCross (U z)) (gramDet (U z))
    let q := fun z => spectralMinus (gramCross (U z)) (gramDet (U z))
    (∀ z ∈ K, ContinuousAt p z) → (∀ z ∈ K, ContinuousAt q z) →
    (∀ z ∈ K, ∀ u v : ℕ, fee/((u : ℝ)+1)^2 ≤ |((u : ℝ)+1)*p z+((v : ℝ)+1)*q z|) →
    ∃ radius floor : ℝ, 0 < radius ∧ 0 < floor ∧
      ∀ z ∈ Metric.cthickening radius K, (twoColumnGram (U z)).PosDef →
        let hK := twoColumnOperator_isHermitian (U z)
        let V : Matrix «ι» «ι» ℂ := hK.eigenvectorUnitary
        let W := Vᴴ * U z
        let eigen := fun i => (hK.eigenvalues i : ℂ)
        (∀ a : «ι» → ℕ, (∑ i, a i) ≤ «D» → floor < |∑ i, hK.eigenvalues i*((a i : ℝ)+1)|) ∧
        ∀ d ≤ «D», ∀ m : ℝ, 0 < m → ∀ g₁ g₂ : Pol «ι», g₁.totalDegree ≤ d+1 → g₂.totalDegree ≤ d+1 →
          ∃ hd : gaussianPolynomialDerivative m (W.col 0) g₂ -
              gaussianPolynomialDerivative m (W.col 1) g₁ ∈ restrictTotalDegree «ι» ℂ d,
            let Y := (finiteDiagonalCurlInverse d m eigen ⟨_, hd⟩).val
            ∃ A : Pol «ι», Y.totalDegree ≤ d ∧ A.totalDegree ≤ d+2 ∧
              gaussianPolynomialDerivative m (W.col 0) A - gaussianPolynomialAdjoint m (W.col 0) Y = g₁ ∧
              gaussianPolynomialDerivative m (W.col 1) A - gaussianPolynomialAdjoint m (W.col 1) Y = g₂ := by
  intro p q hp hq center
  obtain ⟨radius, floor, hr, hf, all⟩ := compact_shifted_divisor_patch K compact p q hp hq fee paid center
    («D»+Fintype.card «ι»)
  refine ⟨radius, floor, hr, hf, ?_⟩
  intro z hz hG hK V W eigen
  have current (a : «ι» → ℕ) (ha : (∑ i, a i) ≤ «D») :
      floor < |∑ i, hK.eigenvalues i*((a i : ℝ)+1)| := by
    obtain ⟨u, hu, v, hv, row⟩ := shifted_occupation_eq (U z) hG «D» a ha
    rw [row]
    exact all z hz u hu v hv
  refine ⟨current, ?_⟩
  intro d hd m hm
  apply finite_two_row_transport (U z) hG d m hm
  intro a ha hzero
  have realZero : (∑ i, hK.eigenvalues i*((a i : ℝ)+1)) = 0 := by
    dsimp only [eigen] at hzero
    exact_mod_cast hzero
  have pos := current a (ha.trans hd)
  rw [realZero, abs_zero] at pos
  linarith

section FirstCoefficient
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- Apply each coefficient of the frozen matrix symbol, or each spatial
derivative of that symbol, to the same null direction B. -/
def symbolColumns (T : «ι» → Matrix κ ν ℂ) (B : ν → ℂ) : Matrix κ «ι» ℂ :=
  fun t i => (T i *ᵥ B) t

/-- On the constant initial covector B, the derivative in Y contributes
zero. The remaining two terms of P₁ are its spatial derivative and the
quadratic phase gradient, in that order. -/
def firstCoefficient (spatial symbol : «ι» → Matrix κ ν ℂ) (B : ν → ℂ)
    (H : Matrix «ι» «ι» ℂ) : Matrix κ «ι» ℂ :=
  symbolColumns spatial B + symbolColumns symbol B * H

/-- The two missing readings of the first coefficient vanish by the
actual interpolation H X = f. Transposition is ordinary bilinear
transposition in this identity. -/
theorem firstCoefficient_left (spatial symbol : «ι» → Matrix κ ν ℂ) (B : ν → ℂ)
    (L : Matrix (Fin 2) κ ℂ) (H : Matrix «ι» «ι» ℂ) (sym : H.transpose = H)
    (interp : H * (L * symbolColumns symbol B).transpose =
        -(L * symbolColumns spatial B).transpose) :
    L * firstCoefficient spatial symbol B H = 0 := by
  have h := congrArg (fun A : Matrix «ι» (Fin 2) ℂ => A.transpose) interp
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_neg, sym] at h
  unfold firstCoefficient
  rw [Matrix.mul_add, ← Matrix.mul_assoc, h, add_neg_cancel]

/-- Select a linear section of the image of the actual zeroth symbol.
Its range is one fixed right complement throughout the solve at this
symbol. The chosen section has a finite operator norm. -/
noncomputable def symbolSection (M : Matrix κ ν ℂ) :
    M.mulVecLin.range →ₗ[ℂ] (ν → ℂ) :=
  (M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    M.mulVecLin.range_rangeRestrict).choose

theorem symbolSection_spec (M : Matrix κ ν ℂ) (y : M.mulVecLin.range) :
    M *ᵥ symbolSection M y = (y : κ → ℂ) := by
  have eq := (M.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    M.mulVecLin.range_rangeRestrict).choose_spec
  exact congrArg Subtype.val (DFunLike.congr_fun eq y)

theorem symbolSection_bound (M : Matrix κ ν ℂ) (y : M.mulVecLin.range) :
    ‖symbolSection M y‖ ≤ ‖(symbolSection M).toContinuousLinearMap‖ * ‖(y : κ → ℂ)‖ :=
  (symbolSection M).toContinuousLinearMap.le_opNorm y

/-- Solve the first full (unprojected) coefficient equation in the
fixed right complement. The coefficient is a linear polynomial in Y
and its cost is the norm of the section of this very M₀. -/
theorem first_complementary_coefficient (M : Matrix κ ν ℂ)
    (spatial symbol : «ι» → Matrix κ ν ℂ) (B : ν → ℂ) (null : M *ᵥ B = 0)
    (L : Matrix (Fin 2) κ ℂ) (completeRows : M.mulVecLin.range = L.mulVecLin.ker)
    (H : Matrix «ι» «ι» ℂ) (sym : H.transpose = H)
    (interp : H * (L * symbolColumns symbol B).transpose =
        -(L * symbolColumns spatial B).transpose) :
    let P := firstCoefficient spatial symbol B H
    ∃ C₁ : («ι» → ℂ) →ₗ[ℂ] (ν → ℂ), Complex.I • (M *ᵥ B) = 0 ∧
      (∀ y, C₁ y ∈ (symbolSection M).range) ∧
      (∀ y, Complex.I • (M *ᵥ C₁ y) + Complex.I • (P *ᵥ y) = 0) ∧
      ∀ y, ‖C₁ y‖ ≤ ‖(symbolSection M).toContinuousLinearMap‖ * ‖P *ᵥ y‖ := by
  intro P
  have left : L * P = 0 := firstCoefficient_left spatial symbol B L H sym interp
  have lands (y : «ι» → ℂ) : P.mulVecLin y ∈ M.mulVecLin.range := by
    rw [completeRows, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, left, Matrix.zero_mulVec]
  let outgoing := P.mulVecLin.codRestrict M.mulVecLin.range lands
  let C₁ := -(symbolSection M).comp outgoing
  refine ⟨C₁, by rw [null, smul_zero], ?_, ?_, ?_⟩
  · intro y
    exact ⟨-(outgoing y), by simp [C₁]⟩
  · intro y
    have he := symbolSection_spec M (outgoing y)
    change M *ᵥ symbolSection M (outgoing y) = P *ᵥ y at he
    change Complex.I • (M *ᵥ (-symbolSection M (outgoing y))) + Complex.I • (P *ᵥ y) = 0
    rw [Matrix.mulVec_neg, he, smul_neg, neg_add_cancel]
  · intro y
    change ‖-symbolSection M (outgoing y)‖ ≤ _
    rw [norm_neg]
    exact symbolSection_bound M (outgoing y)

end FirstCoefficient

section OriginalProjection
open Bundle Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Phase1 CriticalEmbedding.Installation
open scoped ContDiff

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "N" => E k

/-- This is sym ∇c, including the actual Christoffel coefficient of G.
The argument C is the Euclidean Riesz representative of the full physical
covector, with its phase and cutoff still inside differentiation. -/
def homogeneousStress (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (C : X → X)
    (z : X) : StrongDual ℝ S :=
  (1/2 : ℝ) • integerFeedbackStressRead j (packetLeviCivitaForm G C z)

theorem homogeneousStress_product (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (C : X → X)
    {z : X} (smooth : ContDiffAt ℝ ∞ G z) (u v : X) :
    2*homogeneousStress j G C z (j.symm (symmetricSquareProduct X u v)) =
      packetLeviCivitaForm G C z u v := by
  simp only [homogeneousStress, ContinuousLinearMap.smul_apply, smul_eq_mul,
    integerFeedbackStressRead_product, ← integerFeedback_lc_symmetric smooth C u v]
  ring

theorem homogeneousStress_smooth (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Y) (C : X → X)
    {Ω : Set X} (op : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (imm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) (hc : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (homogeneousStress j G C) Ω := by
  have df := hg.fderiv_of_isOpen op (m := ∞) (by simp)
  have dc := hc.fderiv_of_isOpen op (m := ∞) (by simp)
  have hess := df.fderiv_of_isOpen op (m := ∞) (by simp)
  have gram := (smooth_frame_gram_coefficients (fderiv ℝ G) df.contMDiffOn imm).contDiffOn
  have form : ContDiffOn ℝ ∞ (packetLeviCivitaForm G C) Ω := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    have uv := (dc.clm_apply (contDiffOn_const (c:=u))).inner ℝ (contDiffOn_const (c:=v))
    have vu := (dc.clm_apply (contDiffOn_const (c:=v))).inner ℝ (contDiffOn_const (c:=u))
    have h := (hess.clm_apply (contDiffOn_const (c:=u))).clm_apply (contDiffOn_const (c:=v))
    exact (uv.add vu).sub (contDiffOn_const.mul ((gram.clm_apply h).inner ℝ hc))
  exact ((integerFeedbackStressRead j).contDiff.comp_contDiffOn form).const_smul (1/2:ℝ)

/-- Read the normal coefficient from the same physical shape row and
the actual derivative of the proposed primary covector. -/
def reconstructedCoefficient (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (z : X) : StrongDual ℝ N :=
  metricRowCoefficient (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (physicalMaterialShapeRow j μ G frame strength z) (homogeneousStress j G C z)

/-- The physical displacement constructed from the primary covector. -/
def reconstructedPosition (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) (z : X) : Y :=
  freeGramRightInverse (fderiv ℝ G z) (μ • C z) +
    frame z (strength z ((InnerProductSpace.toDual ℝ N).symm
      (reconstructedCoefficient j μ G C frame strength z)))

/-- Uniform inverse fee for this same normal coefficient from the
preassigned synthesis floor of the physical divided shape. -/
theorem reconstructedCoefficient_bound (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ)
    (G : X → Y) (C : X → X) (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    {Ω : Set X} (source : PhysicalShapeRowSource μ α G frame strength Ω) {z : X} (hz : z ∈ Ω) :
    ‖reconstructedCoefficient j μ G C frame strength z‖ ≤
      ‖homogeneousStress j G C z‖ * (physicalShapeRieszPrice j/α) := by
  let B := physicalMaterialShapeRow j μ G frame strength
  let R := metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B z)
  have bound := (source.riesz_inverse hz (physicalMaterialShapeRow_read j μ G frame strength
    (source.regular z hz))).2.2
  exact ((homogeneousStress j G C z).opNorm_comp_le R).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

/-- Directly differentiate the Gram-reconstructed displacement of the
same comparison map. The remaining tensor is precisely the readout of
the true stress kernel. Its frame, right inverse and normal lift all
come from the original G, and the argument allows any smooth covector. -/
theorem original_primary_metric_projection (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (μ α : ℝ) (nonzero : μ ≠ 0) (G : X → Y) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N) {Ω : Set X}
    (op : IsOpen Ω) (source : PhysicalShapeRowSource μ α G frame strength Ω)
    (imm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ G x))
    (hc : ContDiffOn ℝ ∞ C Ω) (hf : ContDiffOn ℝ ∞ frame Ω) (hs : ContDiffOn ℝ ∞ strength Ω)
    (normal : ∀ z ∈ Ω, ∀ v : N,
      frame z (strength z v) ∈ (LinearMap.range (fderiv ℝ G z).toLinearMap)ᗮ) :
    let B := physicalMaterialShapeRow j μ G frame strength
    let R := fun x => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
    let V := reconstructedPosition j μ G C frame strength
    ContDiffOn ℝ ∞ V Ω ∧ ∀ x ∈ Ω, ∀ u v : X,
      let t := j.symm (symmetricSquareProduct X u v)
      let stress := t - R x (B x t)
      stress ∈ (B x).ker ∧
        HasDerivAt (fun a : ℝ => inducedMetric (I := 𝓘(ℝ,X)) (fun y => G y + a • V y) x
          ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm v))
          (2*μ*homogeneousStress j G C x stress) 0 := by
  intro B R V
  let T := homogeneousStress j G C
  let e := reconstructedCoefficient j μ G C frame strength
  let ν := fun y => frame y (strength y ((InnerProductSpace.toDual ℝ N).symm (e y)))
  have g : ContDiffOn ℝ ∞ G Ω := fun z hz => (source.regular z hz).contDiffWithinAt
  have df := g.fderiv_of_isOpen op (m := ∞) (by simp)
  have gram := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) df.contMDiffOn imm).contDiffOn
  have surj := source.material_onto j
  have rowReg : ContDiffOn ℝ ∞ B Ω := by
    apply physicalMaterialShapeRow_smooth j μ G frame strength
    intro i
    apply contDiffOn_infty.mpr
    intro d
    exact CriticalEmbedding.NewBatch09.contDiffOn_normalizedNormalShapeRow μ G _ op d
      (g.of_le (by simp)) ((hf.clm_apply (hs.clm_apply contDiffOn_const)).of_le (by simp))
      (fun y hy => normal y hy _)
  have rightReg : ContDiffOn ℝ ∞ R Ω :=
    (contMDiffOn_metricRowRightInverse (fun _ => (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv)
      B contMDiffOn_const rowReg.contMDiffOn (fun _ _ v hv => real_inner_self_pos.mpr hv) surj).contDiffOn
  have eReg : ContDiffOn ℝ ∞ e Ω := (homogeneousStress_smooth j G C op g imm hc).clm_comp rightReg
  let sharp := (InnerProductSpace.toDual ℝ N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have νReg : ContDiffOn ℝ ∞ ν Ω := hf.clm_apply (hs.clm_apply (sharp.contDiff.comp_contDiffOn eReg))
  refine ⟨(gram.clm_apply (hc.const_smul μ)).add νReg, ?_⟩
  intro x hx u v t stress
  have right := (source.riesz_inverse hx
    (physicalMaterialShapeRow_read j μ G frame strength (source.regular x hx))).2.1
  have inKernel : stress ∈ (B x).ker := by
    change B x (t - R x (B x t)) = 0
    rw [map_sub, right, sub_self]
  refine ⟨inKernel, ?_⟩
  have dc := (hc.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dn := (νReg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have geometric := increments_gram_linearized_metric Ω op G g imm (fun y => μ • C y) ν
    (fun y hy => normal y hy _) x hx (dc.const_smul μ) dn u v
  let A := fderiv ℝ G x
  let H := fderiv ℝ (fderiv ℝ G) x u v
  let II := (LinearMap.range A.toLinearMap)ᗮ.starProjection H
  let K := (frame x).comp (strength x)
  have read : B x t = μ⁻¹ • K.adjoint II :=
    physicalMaterialShapeRow_read j μ G frame strength (source.regular x hx) u v
  have pair : inner ℝ II (ν x) = μ * e x (B x t) := by
    calc
      _ = inner ℝ (K.adjoint II) ((InnerProductSpace.toDual ℝ N).symm (e x)) :=
        (K.adjoint_inner_left _ II).symm
      _ = e x (K.adjoint II) := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [read, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ nonzero, one_mul]
  have score : 2*T x t = packetLeviCivitaForm G C x u v :=
    homogeneousStress_product j G C (source.regular x hx) u v
  change 2*T x t = inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u -
    2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint H)) (C x) at score
  apply geometric.congr_deriv
  change inner ℝ (fderiv ℝ (fun y => μ • C y) x u) v +
      inner ℝ (fderiv ℝ (fun y => μ • C y) x v) u -
      2*inner ℝ ((A.adjoint.comp A).inverse (A.adjoint H)) (μ • C x) -
      2*inner ℝ II (ν x) = 2*μ*T x (t - R x (B x t))
  rw [fderiv_fun_const_smul dc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, pair, map_sub]
  change _ - 2*(μ*(T x (R x (B x t)))) = _
  linear_combination -μ * score

/-- Reconstruct the row forcing and the prescribed covector in one actual ambient
position. Its metric derivative tests the covector stress on the kernel of
the same paid shape row, with the material stress metric used by the packet. -/
theorem material_forcing_covector_metric
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    {μ : ℝ} (nonzero : μ ≠ 0) (G : X → Y) (C : X → X) (T : X → StrongDual ℝ S)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    {Ω Z : Set X} (op : IsOpen Ω) {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀)
    (covector : ContDiffOn ℝ ∞ C Ω) (forcing : ContDiffOn ℝ ∞ T Ω) :
    let B := physicalMaterialShapeRow j μ G frame strength
    let H := homogeneousStress j G C
    let coeff := fun x ↦ metricRowCoefficient met (B x) (H x - (1/2 : ℝ) • T x)
    let V := fun x ↦ freeGramRightInverse (fderiv ℝ G x) (μ • C x) +
      frame x (strength x ((InnerProductSpace.toDual ℝ N).symm (coeff x)))
    ContDiffOn ℝ ∞ V Ω ∧ ∀ x ∈ Ω, ∀ u v : X,
      let t := j.symm (symmetricSquareProduct X u v)
      let P := metricKernelProjection met (B x)
      HasDerivAt (fun a : ℝ ↦ inducedMetric (I := 𝓘(ℝ,X)) (fun y ↦ G y + a • V y) x
        ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm u) ((tangentSpaceCastModel 𝓘(ℝ,X) x).symm v))
        (μ * (T x t - T x (P t) + 2 * H x (P t))) 0 := by
  intro B H coeff V
  let R := fun x ↦ metricRowRightInverse met (B x)
  let ν := fun x ↦ frame x (strength x ((InnerProductSpace.toDual ℝ N).symm (coeff x)))
  have right : ContDiffOn ℝ ∞ R Ω :=
    (contMDiffOn_metricRowRightInverse (fun _ ↦ met) B contMDiffOn_const
      geo.rowSmooth.contMDiffOn (fun _ _ ↦ positive) geo.onto).contDiffOn
  have regularH := homogeneousStress_smooth j G C op geo.smooth geo.immersion covector
  have regCoeff : ContDiffOn ℝ ∞ coeff Ω :=
    (regularH.sub (forcing.const_smul (1/2 : ℝ))).clm_comp right
  let sharp := (InnerProductSpace.toDual ℝ N).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have regν : ContDiffOn ℝ ∞ ν Ω :=
    geo.frameSmooth.clm_apply (geo.strengthSmooth.clm_apply (sharp.contDiff.comp_contDiffOn regCoeff))
  have dg := geo.smooth.fderiv_of_isOpen op (m := ∞) (by simp)
  have gram := (freeGramRightInverse_contMDiffOn (fderiv ℝ G) dg.contMDiffOn geo.immersion).contDiffOn
  refine ⟨(gram.clm_apply (covector.const_smul μ)).add regν, ?_⟩
  intro x hx u v t P
  have dc := (covector.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have dn := (regν.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  have geometric := increments_gram_linearized_metric Ω op G geo.smooth geo.immersion
    (fun y ↦ μ • C y) ν (fun y hy ↦ geo.normal y hy _) x hx (dc.const_smul μ) dn u v
  let A := fderiv ℝ G x
  let J := fderiv ℝ (fderiv ℝ G) x u v
  let II := (LinearMap.range A.toLinearMap)ᗮ.starProjection J
  let K := (frame x).comp (strength x)
  have row : B x t = μ⁻¹ • K.adjoint II := geo.reading x hx u v
  have pair : inner ℝ II (ν x) = μ * coeff x (B x t) := by
    calc
      _ = inner ℝ (K.adjoint II) ((InnerProductSpace.toDual ℝ N).symm (coeff x)) :=
        (K.adjoint_inner_left _ II).symm
      _ = coeff x (K.adjoint II) := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
      _ = _ := by rw [row,map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ nonzero,one_mul]
  have score := homogeneousStress_product j G C (geo.smooth.contDiffAt (op.mem_nhds hx)) u v
  change 2 * H x t = inner ℝ (fderiv ℝ C x u) v + inner ℝ (fderiv ℝ C x v) u -
    2 * inner ℝ ((A.adjoint.comp A).inverse (A.adjoint J)) (C x) at score
  apply geometric.congr_deriv
  change inner ℝ (fderiv ℝ (fun y ↦ μ • C y) x u) v +
    inner ℝ (fderiv ℝ (fun y ↦ μ • C y) x v) u -
    2 * inner ℝ ((A.adjoint.comp A).inverse (A.adjoint J)) (μ • C x) -
    2 * inner ℝ II (ν x) = _
  rw [fderiv_fun_const_smul dc,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,pair]
  change _ - 2 * (μ * ((H x - (1/2 : ℝ) • T x) (R x (B x t)))) =
    μ * (T x t - T x (t - R x (B x t)) + 2 * H x (t - R x (B x t)))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sub,map_sub]
  linear_combination -μ * score

/-- Place a cut-off covector and the actual tensor forcing on their shared
buffer. The chart strain is computed throughout the domain, including the
derivative of the cutoff on its transition region. -/
theorem exists_placed_material_forcing_covector
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M]
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (e : OpenPartialHomeomorph M X) (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ t : S, t ≠ 0 → 0 < met t t) {μ : ℝ} (nonzero : μ ≠ 0)
    (χ : X → ℝ) (C : X → X) (T : X → StrongDual ℝ S)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    {Ω Z K : Set X} (op : IsOpen Ω) (inside : Ω ⊆ e.target) (compact : IsCompact K)
    (buffer : K ⊆ Ω) (cutoff : tsupport χ ⊆ K) (supportT : ∀ x ∈ Ω, x ∉ K → T x = 0)
    (hχ : ContDiffOn ℝ ∞ χ Ω) (hc : ContDiffOn ℝ ∞ C Ω) (hT : ContDiffOn ℝ ∞ T Ω)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ} :
    let G := F ∘ (e.symm : X → M)
    let B := physicalMaterialShapeRow j μ G frame strength
    let C₀ := fun x ↦ χ x • C x
    let H := homogeneousStress j G C₀
    let coeff := fun x ↦ metricRowCoefficient met (B x) (H x - (1/2 : ℝ) • T x)
    let V := fun x ↦ freeGramRightInverse (fderiv ℝ G x) (μ • C₀ x) +
      frame x (strength x ((InnerProductSpace.toDual ℝ N).symm (coeff x)))
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    ∃ U : M → Y, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ U ∧ tsupport U ⊆ e.symm '' K ∧
      (∀ x ∈ Ω, U ∘ (e.symm : X → M) =ᶠ[𝓝 x] V) ∧ ∀ x ∈ Ω, ∀ u v : X,
        let t := j.symm (symmetricSquareProduct X u v)
        let P := metricKernelProjection met (B x)
        quarticPacketComponent e u v (linearStrain (I := 𝓘(ℝ,X)) μ F U) x =
          T x t - T x (P t) + 2 * H x (P t) := by
  classical
  intro G B C₀ H coeff V geo
  obtain ⟨regular,measured⟩ := material_forcing_covector_metric j met positive nonzero G C₀ T
    frame strength op geo (hχ.smul hc) hT
  let f := Ω.indicator V
  have germ {x : X} (hx : x ∈ Ω) : f =ᶠ[𝓝 x] V := by
    filter_upwards [op.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have vanishes {x : X} (out : x ∉ K) : f x = 0 := by
    by_cases hx : x ∈ Ω
    · have nearχ := notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ out (cutoff h))
      have «near» : C₀ =ᶠ[𝓝 x] (fun _ ↦ (0 : X)) :=
        nearχ.mono (fun y hy ↦ by change χ y = 0 at hy; simp only [C₀,hy,zero_smul])
      have form : packetLeviCivitaForm G C₀ x = 0 := by
        ext u v
        change inner ℝ (fderiv ℝ C₀ x u) v + inner ℝ (fderiv ℝ C₀ x v) u -
          2 * inner ℝ _ (C₀ x) = 0
        rw [«near».fderiv_eq,«near».eq_of_nhds]
        simp
      have hs : H x = 0 := by simp [H,homogeneousStress,form]
      have zero : coeff x = 0 := by
        simp [coeff,hs,supportT x hx out,metricRowCoefficient]
      rw [show f x = V x from indicator_of_mem hx _]
      simp [V,zero,«near».eq_of_nhds]
    · exact indicator_of_notMem hx _
  have smoothf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact (regular.contDiffAt (op.mem_nhds hx)).congr_of_eventuallyEq (germ hx)
    · have outer : x ∉ K := fun h ↦ hx (buffer h)
      have zero : f =ᶠ[𝓝 x] (fun _ ↦ (0 : Y)) := by
        filter_upwards [compact.isClosed.compl_mem_nhds outer] with y hy
        exact vanishes hy
      exact (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq zero
  have supp : tsupport f ⊆ K := closure_minimal (fun _ h ↦ by
    by_contra out
    exact h (vanishes out)) compact.isClosed
  have image := compact.image_of_continuousOn (e.continuousOn_symm.mono (buffer.trans inside))
  have buffered : closure (e.symm '' K) ⊆ e.source := by
    rw [image.isClosed.closure_eq]
    rintro _ ⟨z,hz,rfl⟩
    exact e.map_target (inside (buffer hz))
  obtain ⟨regU,suppU,_,placed⟩ := CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer
    e chart f smoothf.contDiffOn supp buffered
  let U := e.source.indicator (f ∘ (e : M → X))
  have localU (x : X) (hx : x ∈ Ω) : U ∘ (e.symm : X → M) =ᶠ[𝓝 x] V :=
    (placed x (inside hx)).symm.trans (germ hx)
  refine ⟨U,regU,by simpa only [image.isClosed.closure_eq] using suppU,localU,?_⟩
  intro x hx u v t P
  have speed := increments_inducedMetric_hasDerivAt G V x u v
    ((geo.smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((regular.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
  have read := speed.unique (measured x hx u v)
  have cross := metricCrossTerm_chart_eqOn e chart F U smooth regU u v (inside hx)
  change _ = inner ℝ (fderiv ℝ G x u) (fderiv ℝ (U ∘ (e.symm : X → M)) x v) +
    inner ℝ (fderiv ℝ (U ∘ (e.symm : X → M)) x u) (fderiv ℝ G x v) at cross
  rw [(localU x hx).fderiv_eq (𝕜 := ℝ)] at cross
  change μ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,X)) F U) u v x = _
  rw [cross,read,← mul_assoc,inv_mul_cancel₀ nonzero,one_mul]

open GaussianPrimary

/-- At every point of an actual Gaussian footprint the placed reference
projection equals the stress reading left after normal reconstruction.
The local position formula is the only identification needed when a
pair of computed amplitudes is packaged into a FixedGaussianSite. -/
theorem placed_source_projection_eq_kernel {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ,X) ∞ M] (site : FixedGaussianSite n M)
    (F : M → Y) (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ F)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ α : ℝ) (nonzero : μ ≠ 0) (C : X → X)
    (frame : X → N →L[ℝ] Y) (strength : X → N →L[ℝ] N)
    {Ω : Set X} (op : IsOpen Ω) (buffer : site.footprint ⊆ Ω) (inside : Ω ⊆ site.chart.target) :
    let G := F ∘ (site.chart.symm : X → M)
    let B := physicalMaterialShapeRow j μ G frame strength
    let R := fun x => metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (B x)
    PhysicalShapeRowSource μ α G frame strength Ω →
    (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    ContDiffOn ℝ ∞ C Ω → ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    (∀ x ∈ Ω, ∀ v : N, frame x (strength x v) ∈ (LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ) →
    EqOn site.localReal (reconstructedPosition j μ G C frame strength) Ω →
    ∀ x ∈ site.footprint, ∀ u v : X,
      let t := j.symm (symmetricSquareProduct X u v)
      site.sourceProjection F μ u v =ᶠ[𝓝 x]
        fun z => 2*homogeneousStress j G C z (t - R z (B z t)) := by
  intro G B R source imm hc hf hs normal placed x hx u v t
  let V := reconstructedPosition j μ G C frame strength
  obtain ⟨hV, measure⟩ := original_primary_metric_projection j μ α nonzero G C frame strength
    op source imm hc hf hs normal
  filter_upwards [op.mem_nhds (buffer hx)] with z hz
  have same : site.localReal =ᶠ[𝓝 z] V := by
    filter_upwards [op.mem_nhds hz] with y hy
    exact placed hy
  have amplitude (w : X) : fderiv ℝ V z w = site.sourceOscillation z w := by
    let y := offset site.center site.width z
    have back : site.center + (site.width:ℝ) • y = z := by
      dsimp only [y,offset]
      rw [smul_smul,mul_inv_cancel₀ site.width.property.ne',one_smul]
      abel
    have raw := (GaussianPrimary.position_derivatives site.covector site.realProfile site.imagProfile
      site.width.property.ne' site.center y w
      ((site.smoothCutoff.smul site.smoothReal).differentiable (by simp) y)
      ((site.smoothCutoff.smul site.smoothImag).differentiable (by simp) y)).1
    rw [back] at raw
    rw [← same.fderiv_eq (𝕜 := ℝ)]
    exact raw
  have reference (w : X) : weightChartVelocity site.chart F z w = fderiv ℝ G z w := by
    unfold weightChartVelocity
    erw [← CriticalEmbedding.Convergence.Smoothing.fderiv_chart_repr_apply F site.chart site.maximal (inside hz)
      (smooth.contMDiffAt.mdifferentiableAt (by simp)) w] <;> rfl
  have full := increments_inducedMetric_hasDerivAt G V z u v
    ((source.regular z hz).differentiableAt (by simp))
    ((hV.contDiffAt (op.mem_nhds hz)).differentiableAt (by simp))
  have scale := full.unique (measure z hz u v).2
  have projected : site.sourceProjection F μ u v z =
      μ⁻¹ * (inner ℝ (fderiv ℝ G z u) (fderiv ℝ V z v) +
        inner ℝ (fderiv ℝ V z u) (fderiv ℝ G z v)) := by
    rw [amplitude v,amplitude u,← reference u,← reference v]
    simp only [FixedGaussianSite.sourceOscillation,FixedGaussianSite.sourceProjection,
      FixedGaussianSite.projectedQuadrature,Bool.false_eq_true,if_false,if_true,
      real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
    ring
  rw [projected,scale]
  field_simp [nonzero] <;> ring

end OriginalProjection

open CriticalEmbedding.Convergence in
/-- Keep the wavelength outside the finite spatial charge. The exponent
that remains after paying the center loss can be chosen anywhere below
the early block reserve. In particular this applies to the actual
mass loss n(δ/2+ν) in the lattice sum. -/
theorem native_transport_after_spatial_loss (n r : ℕ) {h w d b loss target : ℝ}
    (hh : 0 < h) (small : h ≤ 1) (hw : 0 ≤ w) (hd : 0 ≤ d) (hb : 0 < b)
    (ratio : d/b ≤ h^(physicalFeedbackMargin r)) (budget : target+loss ≤ 4) :
    h^(-loss) * (w*(d/b)^(nativeGridFeedbackDepth n r+1)) ≤ w*h^target := by
  let S := nativeGridFeedbackDepth n r+1
  let γ := physicalFeedbackMargin r
  have enough : target+loss ≤ γ*(S:ℝ) := by
    have paid := (nativeGridFeedbackDepth_spec n r).1
    dsimp only [γ,S]
    linarith
  have power : (d/b)^S ≤ h^(target+loss) := calc
    _ ≤ (h^γ)^S := pow_le_pow_left₀ (div_nonneg hd hb.le) ratio _
    _ = h^(γ*(S:ℝ)) := (Real.rpow_mul_natCast hh.le _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh small enough
  calc
    _ ≤ h^(-loss)*(w*h^(target+loss)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left power hw) (Real.rpow_nonneg hh.le _)
    _ = w*(h^(-loss)*h^(target+loss)) := by ring
    _ = _ := by rw [← Real.rpow_add hh]; ring_nf

end PrimaryGaussianTransport
end CriticalEmbedding.Endpoint
