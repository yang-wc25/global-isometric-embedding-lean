import CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge

/-!
# Zero-`Coefficients/` Grade-Flattened Universal `compactMarkBox` Transfer (`Neon2MainTransportMarkBox`)

Closes the exact scale-free link between `exists_global_room_transport_menu` (`globalNativeTaylorMark`
with `entryTaylor` derivatives of size `O(b^(-k))` and normalized history growth `(1 + gap⁻¹)^grade`)
and the pure Stage-A universal menu `univGrowingMenu ... (grade := fun _ => 0)`:

1. **`flattenPolynomialMark`**:
   Absorbs `m.width ^ grade j` directly into `m.realCoeff j` and `m.imagCoeff j` while preserving
   `m.width` verbatim! Proves that:
   - `flattenPolynomialMark_polynomial`: `(flattenPolynomialMark grade m).polynomial coord (fun _ => 0) ... = m.polynomial coord grade ...`,
   - `flattenPolynomialMark_chartAmplitude`: identical `chartAmplitude` and `growingPrimaryProfile`,
   - `flattenPolynomialMark_windowDifference`: identical `windowDifference` (exact same `x.width = d`!),
   - `univGrowingMenu_flat_material_eq`: `univGrowingMenu ... (grade := fun _ => 0) .material ... (polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p))) = A.material ... p` **IDENTICALLY**!
2. **`exists_universal_markedReceiver_frozenCoeff_price`**:
   Using `exists_marked_material_buffer_jet_price` on `univCompactBox n S_ord D₀ M_H c_pd M_ξ`,
   proves a **pure Stage-A constant `C_mark ≥ 0`** (independent of `h`, `b`, `gap`, and the room)
   satisfying for EVERY slot `v : NativeFrozenSlot ...` and component `a`:
   `(b : ℝ) ^ v.1.2.val * ‖nativeTaylorCoefficient Q (n * (D₀ + 1)) rows z p v a‖ ≤ C_mark * M_grade v.1.1.1`!
3. **`flattenGlobalNativeTaylorMark_mem_compactMarkBox`**:
   Combines (1), (2), and `transport_gap_absorption_cap` (`((d : ℝ) / b) * (1 + gap⁻¹) ≤ 1`,
   `(d : ℝ) ≤ b`, `(b : ℝ) ≤ 1`), showing that `d ^ (shift + k) * (d / b) ^ posGrade * b ^ (-k) * (1 + gap⁻¹) ^ posGrade ≤ 1`,
   so `polynomialMarkToParam (flattenPolynomialMark ... (globalNativeTaylorMark ... (d / b, p)))`
   lies in ONE **100% pure Stage-A `compactMarkBox`** with ZERO `b⁻¹` and ZERO `gap⁻¹`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Matrix MvPolynomial Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportMarkBox

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportRoomSolver

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Width-Preserving Grade-Flattening of `PolynomialMark` -/

section FlattenMark

variable {J : Type*} {n N : ℕ}

/-- Absorb `m.width ^ grade j` into `realCoeff` and `imagCoeff` while keeping `m.width` verbatim. -/
def flattenPolynomialMark (grade : J → ℕ) (m : PolynomialMark J n N) : PolynomialMark J n N where
  width := m.width
  weight := m.weight
  frequency := m.frequency
  damping := m.damping
  chirp := m.chirp
  realCoeff j := m.width ^ grade j • m.realCoeff j
  imagCoeff j := m.width ^ grade j • m.imagCoeff j

theorem flattenPolynomialMark_polynomial [Fintype J] (grade : J → ℕ) (m : PolynomialMark J n N)
    (coord : Fin n → E n →L[ℝ] ℝ) (multi : J → Fin n → ℕ) (c : J → E N) (y : E n) :
    (flattenPolynomialMark grade m).polynomial coord (fun _ => 0) multi (fun j => m.width ^ grade j • c j) y =
      m.polynomial coord grade multi c y := by
  unfold PolynomialMark.polynomial flattenPolynomialMark
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pow_zero, one_mul, smul_smul, mul_comm]

theorem flattenPolynomialMark_chirped [Fintype J] (grade : J → ℕ) (m : PolynomialMark J n N)
    (coord : Fin n → E n →L[ℝ] ℝ) (multi : J → Fin n → ℕ) (im : Bool) (y : E n) :
    (flattenPolynomialMark grade m).chirped coord (fun _ => 0) multi im y =
      m.chirped coord grade multi im y := by
  have h1 := flattenPolynomialMark_polynomial grade m coord multi m.realCoeff y
  have h2 := flattenPolynomialMark_polynomial grade m coord multi m.imagCoeff y
  unfold PolynomialMark.chirped
  dsimp only [flattenPolynomialMark] at h1 h2 ⊢
  rw [h1, h2]

theorem flattenPolynomialMark_chartAmplitude [Fintype J] (grade : J → ℕ)
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ) (coord : Fin n → E n →L[ℝ] ℝ)
    (multi : J → Fin n → ℕ) (cut im : Bool) (ρ : ℝ) (y : E n) :
    (flattenPolynomialMark grade m).chartAmplitude χ coord (fun _ => 0) multi cut im ρ y =
      m.chartAmplitude χ coord grade multi cut im ρ y := by
  unfold PolynomialMark.chartAmplitude
  rw [flattenPolynomialMark_chirped]
  rfl

theorem flattenPolynomialMark_growingPrimaryProfile [Fintype J] (grade : J → ℕ)
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ) (coord : Fin n → E n →L[ℝ] ℝ)
    (multi : J → Fin n → ℕ) (cut im : Bool) (ρ : ℝ) (y : E n) :
    growingPrimaryProfile (flattenPolynomialMark grade m) χ coord (fun _ => 0) multi cut im ρ y =
      growingPrimaryProfile m χ coord grade multi cut im ρ y := by
  unfold growingPrimaryProfile
  rw [flattenPolynomialMark_chartAmplitude]

theorem flattenPolynomialMark_windowDifference [Fintype J] (grade : J → ℕ)
    (m : PolynomialMark J n N) (χ : E n → ℝ) (coord : Fin n → E n →L[ℝ] ℝ)
    (multi : J → Fin n → ℕ) (u v : E n) (ρ : ℝ) (y : E n) :
    (flattenPolynomialMark grade m).windowDifference χ coord (fun _ => 0) multi u v ρ y =
      m.windowDifference χ coord grade multi u v ρ y := by
  unfold PolynomialMark.windowDifference
  have hF : (flattenPolynomialMark grade m).chirped coord (fun _ => 0) multi false =
      m.chirped coord grade multi false := funext fun t => flattenPolynomialMark_chirped grade m coord multi false t
  have hT : (flattenPolynomialMark grade m).chirped coord (fun _ => 0) multi true =
      m.chirped coord grade multi true := funext fun t => flattenPolynomialMark_chirped grade m coord multi true t
  rw [hF, hT]; rfl

/-- **Exact Material Equality for Grade-Flattened `univGrowingMenu`**:
`univGrowingMenu ... (grade := fun _ => 0)` at `polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p))`
produces the **literally identical** `FixedGaussianMaterial` as `A.material` at `p`! -/
theorem univGrowingMenu_flat_material_eq [Fintype J] {P M «ι» : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [Fintype «ι»]
    (A : GrowingPrimaryMenu J P n)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (site : MixedPhysicalSite Key «ι» n M) (s : «ι») (p : P) (center : E n) (d ρ : Pos)
    (target : primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y => A.cutoff ((ρ : ℝ) • y)) center d ⊆
      site.window s) :
    (univGrowingMenu J n A.cutoff A.compactCutoff A.smoothCutoff A.coordinate (fun _ => 0) A.powers
        M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).material site s
      (polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p)))
      center d ρ target window =
    A.material site s p center d ρ target window := by
  have hCos : (fun y => (markParamToPolynomialMark (polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p)))).chartAmplitude
      A.cutoff A.coordinate (fun _ => 0) A.powers false false (ρ : ℝ) y) =
      (fun y => (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers false false (ρ : ℝ) y) := by
    funext y
    rw [markParamToPolynomialMark_polynomialMarkToParam, flattenPolynomialMark_chartAmplitude]
  have hSin : (fun y => (markParamToPolynomialMark (polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p)))).chartAmplitude
      A.cutoff A.coordinate (fun _ => 0) A.powers false true (ρ : ℝ) y) =
      (fun y => (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers false true (ρ : ℝ) y) := by
    funext y
    rw [markParamToPolynomialMark_polynomialMarkToParam, flattenPolynomialMark_chartAmplitude]
  have hFreq : (markParamToPolynomialMark (polynomialMarkToParam (flattenPolynomialMark A.grade (A.mark p)))).frequency =
      (A.mark p).frequency := by
    rw [markParamToPolynomialMark_polynomialMarkToParam]; rfl
  dsimp only [GrowingPrimaryMenu.material, univGrowingMenu, growingPrimary_material]
  congr 1

end FlattenMark

/-! ## Section 2: Pure Stage-A `b^k`-Weighted `nativeTaylorCoefficient` Bound & `compactMarkBox` Membership -/

section UniversalFrozenCoeff

variable {n k : ℕ} {S τ : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]

private lemma norm_prod_X_pow_coeff_le_one (n : ℕ) (e : Fin n →₀ ℕ) (α : Fin n →₀ ℕ) :
    ‖(∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ) ^ (e i)).coeff α‖ ≤ 1 := by
  have hMon : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ) ^ (e i)) = monomial e (1 : ℂ) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hMon, coeff_monomial]
  split_ifs <;> simp

private lemma norm_entryTaylor_coeff_le {n : ℕ} (a : E n → ℂ) (z : E n) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hDeriv : ‖iteratedFDeriv ℝ k a z‖ ≤ B) (α : Fin n →₀ ℕ) :
    ‖(entryTaylor a z k).coeff α‖ ≤ (n : ℝ) ^ k / (k.factorial : ℝ) * B := by
  unfold entryTaylor
  rw [coeff_C_mul, norm_mul, norm_inv, Complex.norm_natCast, coeff_sum]
  have hTerm (word : Fin k → Fin n) :
      ‖(C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) *
          ∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)).coeff α‖ ≤ B := by
    rw [coeff_C_mul, norm_mul]
    have hProd : (∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)) =
        monomial (∑ l : Fin k, Finsupp.single (word l) 1) (1 : ℂ) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    have hCoeffLe : ‖(∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)).coeff α‖ ≤ 1 := by
      rw [hProd, coeff_monomial]; split_ifs <;> simp
    have hEval : ‖iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))‖ ≤ B := by
      calc
        ‖iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))‖
            ≤ ‖iteratedFDeriv ℝ k a z‖ * ∏ l : Fin k, ‖EuclideanSpace.basisFun (Fin n) ℝ (word l)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ k a z‖ := by
              simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single, norm_one,
                Finset.prod_const_one, mul_one]
        _ ≤ B := hDeriv
    exact (mul_le_mul hEval hCoeffLe (norm_nonneg _) hB).trans_eq (mul_one B)
  have hSum : ‖∑ word : Fin k → Fin n,
      (C (iteratedFDeriv ℝ k a z (fun l => EuclideanSpace.basisFun (Fin n) ℝ (word l))) *
        ∏ l : Fin k, (X (word l) : MvPolynomial (Fin n) ℂ)).coeff α‖ ≤ (n : ℝ) ^ k * B := by
    calc
      ‖∑ word : Fin k → Fin n, _‖ ≤ ∑ word : Fin k → Fin n, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _word : Fin k → Fin n, B := Finset.sum_le_sum fun w _ => hTerm w
      _ = (n : ℝ) ^ k * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
  calc
    ((k.factorial : ℝ))⁻¹ * ‖∑ word : Fin k → Fin n, _‖
        ≤ ((k.factorial : ℝ))⁻¹ * ((n : ℝ) ^ k * B) :=
          mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (n : ℝ) ^ k / (k.factorial : ℝ) * B := by ring

private lemma norm_frozenRow_coeff_le {n : ℕ} (capD k : ℕ) (P : E n → MvPolynomial (Fin n) ℂ) (z : E n)
    (B : ℝ) (hB : 0 ≤ B)
    (hDeriv : ∀ b : Fin n → Fin (capD + 1),
      ‖iteratedFDeriv ℝ k (fun x => (P x).coeff (boundedMomentExponent capD b)) z‖ ≤ B)
    (α : Fin n →₀ ℕ) :
    ‖(frozenRow capD k P z).coeff α‖ ≤ ((capD + 1 : ℝ) ^ n * ((n : ℝ) ^ k / (k.factorial : ℝ))) * B := by
  unfold frozenRow
  rw [coeff_sum]
  have hTerm (b : Fin n → Fin (capD + 1)) :
      ‖((∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ) ^ (b i).val) *
        entryTaylor (fun x => (P x).coeff (boundedMomentExponent capD b)) z k).coeff α‖ ≤
        (n : ℝ) ^ k / (k.factorial : ℝ) * B := by
    have hMon : (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℂ) ^ (b i).val) =
        monomial (boundedMomentExponent capD b) (1 : ℂ) := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
    rw [hMon, coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      exact norm_entryTaylor_coeff_le _ z k B hB (hDeriv b) (α - boundedMomentExponent capD b)
    · rw [norm_zero]; positivity
  calc
    ‖∑ b : Fin n → Fin (capD + 1), _‖ ≤ ∑ b : Fin n → Fin (capD + 1), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin n → Fin (capD + 1), ((n : ℝ) ^ k / (k.factorial : ℝ) * B) :=
          Finset.sum_le_sum fun b _ => hTerm b
    _ = ((capD + 1 : ℝ) ^ n * ((n : ℝ) ^ k / (k.factorial : ℝ))) * B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
          ring

private lemma univ_markedReceiverRow_smul_C {Z : Type*}
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (μ : ℝ)
    (G : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
    (strength : E n → E k →L[ℝ] E k)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (f : Z → Fin n → MvPolynomial (Fin n) ℂ) (D₀ : ℕ) (a : Fin (criticalDim n)) (s : Fin 3)
    (c : ℂ) (p : Z × E n) :
    markedReceiverRow basis j μ G frame strength H ξ (fun z i => C c * f z i) D₀ a s p =
      C c * markedReceiverRow basis j μ G frame strength H ξ f D₀ a s p := by
  dsimp only [markedReceiverRow, nativeReceiverPolynomial, receiverPolynomial]
  have hReb : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (q : MvPolynomial (Fin n) ℂ),
      rebasePolynomial (D₀ + 1) A (C c * q) = C c * rebasePolynomial (D₀ + 1) A q := fun A q => by
    simp only [rebasePolynomial, coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]
  have hEnv : ∀ (m : ℝ) (Hm : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) (q : MvPolynomial (Fin n) ℂ),
      PrimaryGaussianTransport.envelopeRow m Hm l (C c * q) =
        C c * PrimaryGaussianTransport.envelopeRow m Hm l q := fun m Hm l q => by
    simp only [PrimaryGaussianTransport.envelopeRow, pderiv_C_mul]; ring
  rw [← hReb]
  congr 1
  have hVec (a₀ b₀ a₁ b₁ a₂ b₂ : MvPolynomial (Fin n) ℂ)
      (h0 : a₀ = C c * b₀) (h1 : a₁ = C c * b₁) (h2 : a₂ = C c * b₂) :
      ![a₀, a₁, a₂] s = C c * ![b₀, b₁, b₂] s := by
    fin_cases s
    · exact h0
    · exact h1
    · exact h2
  refine hVec _ _ _ _ _ _ ?_ ?_ ?_
  · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEnv]; ring
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Pure Stage-A `b^k`-Weighted Bound on `nativeTaylorCoefficient`**:
Produces ONE Stage-A constant `C_mark ≥ 0` (independent of `h`, `b`, `gap`, and the room) such that
whenever `fs` has per-grade polynomial cut norm `polyCutNorm D₀ (fs.get u p l) ≤ M_grade u`,
EVERY frozen Taylor coefficient satisfies
`(b : ℝ) ^ v.1.2.val * ‖nativeTaylorCoefficient Q (n * (D₀ + 1)) rows z p v a‖ ≤ C_mark * M_grade v.1.1.1`! -/
theorem exists_universal_markedReceiver_frozenCoeff_price
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (basis : Module.Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (S_ord D₀ Q : ℕ)
    (M_H c_pd M_ξ : ℝ) (hc : 0 < c_pd)
    (cG G₀ H₀ E₀ : ℝ) (cg : 0 < cG) (gg : 0 ≤ G₀) (hh : 0 ≤ H₀) (ee : 0 ≤ E₀) :
    ∃ C_mark : ℝ, 0 ≤ C_mark ∧
      ∀ (b : Pos) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ («G» : E n → E (criticalDim n)) (frame : E n → E k →L[ℝ] E (criticalDim n))
        (strength : E n → E k →L[ℝ] E k) (O Z : Set (E n)), IsOpen O → Z ⊆ O →
      ∀ R₀ R_B F₀ E₁ : ℝ, PhysicalSourceRowGeometry j μ «G» frame strength O Z b b (Q + 1) cG G₀ R₀ R_B F₀ E₁ →
      ForcingJet (Q + 1) b O Z (μ⁻¹ • ShapeResponse.rawHessian «G») H₀ →
      ForcingJet (Q + 1) b O Z (normalSynthesisMap j μ «G» frame strength) E₀ →
      ∀ (H : P → Matrix (Fin n) (Fin n) ℂ) (ξ : P → StrongDual ℝ (E n))
        (fs : List (P → Fin n → MvPolynomial (Fin n) ℂ)) (hLen : fs.length = S_ord + 1)
        (z : P → E n) (p : P),
        z p ∈ Z → (hSymm : (H p).transpose = H p) →
        (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ) →
      ∀ (M_grade : Fin fs.length → ℝ), (∀ u, 0 < M_grade u) →
        (∀ u : Fin fs.length, ∀ l : Fin n,
          ((fs.get u p) l).totalDegree ≤ D₀ ∧ polyCutNorm D₀ ((fs.get u p) l) ≤ M_grade u) →
        let U := Fin fs.length × Fin 3
        let cap := n * (D₀ + 1)
        let rows := fun (u : U) a => markedReceiverRow basis j μ «G» frame strength H ξ (fs.get u.1) D₀ a u.2
        ∀ (v : NativeFrozenSlot U n cap Q) (a : Fin (criticalDim n)),
          (b : ℝ) ^ v.1.2.val * ‖nativeTaylorCoefficient Q cap rows z p v a‖ ≤ C_mark * M_grade v.1.1.1 := by
  classical
  let K_u := univCompactBox n S_ord D₀ M_H c_pd M_ξ
  let Ω_u : Set (UnivBoxParam n S_ord D₀) := (omegaHess n ×ˢ Set.univ) ×ˢ Set.univ
  have hKuComp : IsCompact K_u := isCompact_univCompactBox n S_ord D₀ M_H c_pd M_ξ
  have hΩuOpen : IsOpen Ω_u := ((isOpen_omegaHess n).prod isOpen_univ).prod isOpen_univ
  have hKuSub : K_u ⊆ Ω_u := fun p hp => ⟨compactHessXi_subset_omegaHess n hc hp.1, mem_univ _⟩
  let H_u : UnivBoxParam n S_ord D₀ → Matrix (Fin n) (Fin n) ℂ := fun p => hessVecToSymMatrix p.1.1
  let ξ_u : UnivBoxParam n S_ord D₀ → StrongDual ℝ (E n) := fun p => p.1.2
  let fs_u : List (UnivBoxParam n S_ord D₀ → Fin n → MvPolynomial (Fin n) ℂ) :=
    List.ofFn (fun u : Fin (S_ord + 1) => univPolyCol (D₀ := D₀) u)
  have hsH_u (a l : Fin n) : ContDiffOn ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => H_u p a l) Ω_u := by
    have h1 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (a, l)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (a, l) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun p : UnivBoxParam n S_ord D₀ => p.1.1 (l, a)) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (l, a) : HessVec n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
        (contDiff_fst.comp contDiff_fst)
    exact ((h1.add h2).div_const 2).contDiffOn
  have hsξ_u : ContDiffOn ℝ ∞ ξ_u Ω_u := (contDiff_snd.comp contDiff_fst).contDiffOn
  have hsc_u : ∀ f ∈ fs_u, SmoothColumnOn Ω_u f := by
    intro f hf
    rw [List.mem_ofFn] at hf
    obtain ⟨u, rfl⟩ := hf
    intro i e
    have hCoeff : (fun p : UnivBoxParam n S_ord D₀ => (univPolyCol u p i).coeff e) =
        if he : e.sum (fun _ k => k) ≤ D₀ then
          let hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
          let e₀ : CutExp n D₀ :=
            ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
              (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
          fun p => p.2 u i e₀
        else fun _ => 0 := by
      funext p
      split_ifs with he
      · have hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
        let e₀ : CutExp n D₀ :=
          ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
            (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
        have he₀ : cutExpToFinsupp e₀ = e := by ext j; rfl
        have hBack := congrArg (fun v : CutSpace n D₀ => v e₀) ((cutSpaceEquiv n D₀).symm_apply_apply (p.2 u i))
        simpa only [univPolyCol, cutSpaceEquiv, LinearEquiv.coe_symm_mk, WithLp.ofLp_toLp, he₀] using hBack
      · by_contra hne
        have hdeg := (le_totalDegree (mem_support_iff.mpr hne)).trans
          ((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₀ (p.2 u i)).property)
        exact he hdeg
    rw [hCoeff]
    split_ifs with he
    · have hSum : ∑ j : Fin n, e j ≤ D₀ := by rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
      let e₀ : CutExp n D₀ :=
        ⟨fun j => ⟨e j, Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (e l))
          (Finset.mem_univ j)).trans hSum)⟩, hSum⟩
      let prU : (Fin (S_ord + 1) → Fin n → CutSpace n D₀) →L[ℝ] (Fin n → CutSpace n D₀) :=
        ContinuousLinearMap.proj (R := ℝ) u
      let prI : (Fin n → CutSpace n D₀) →L[ℝ] CutSpace n D₀ := ContinuousLinearMap.proj (R := ℝ) i
      let prE : CutSpace n D₀ →L[ℝ] ℂ :=
        (EuclideanSpace.proj (𝕜 := ℂ) e₀ : CutSpace n D₀ →L[ℂ] ℂ).restrictScalars ℝ
      exact (prE.contDiff.comp (prI.contDiff.comp (prU.contDiff.comp contDiff_snd))).contDiffOn
    · exact contDiffOn_const
  obtain ⟨W_u, hWu, hRowsU⟩ := exists_marked_material_buffer_jet_price (k := k) basis j (Q + 1) D₀
    K_u Ω_u hKuComp hΩuOpen hKuSub H_u ξ_u fs_u hsH_u hsξ_u hsc_u
    (fun p _ => hessVecToSymMatrix_transpose p.1.1) (fun p hp => hp.1.1) cG G₀ H₀ E₀ cg gg hh ee
  let cap := n * (D₀ + 1)
  let C_mark : ℝ := (cap + 1 : ℝ) ^ n * ((max 1 (n : ℝ)) ^ Q) * (2 * W_u)
  refine ⟨C_mark, by dsimp only [C_mark]; positivity, ?_⟩
  intro b μ hm hμ1 «G» frame strength O Z opO hZO R₀ R_B F₀ E₁ hGeo hHess hSyn
    H ξ fs hLen z p hzP hSymm hHX M_grade hMgPos hDegNorm U cap' rows v a
  let idxCast : Fin (S_ord + 1) ≃ Fin fs.length := finCongr hLen.symm
  let uSlot : Fin fs.length := v.1.1.1
  let M_u : ℝ := M_grade uSlot
  have hMuPos : 0 < M_u := hMgPos uSlot
  -- Normalize EACH grade `u` independently by `(M_grade (idxCast u))⁻¹` into `K_u`!
  let p_u : UnivBoxParam n S_ord D₀ :=
    ((WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p),
     fun u l => ((M_grade (idxCast u))⁻¹ : ℝ) •
       (cutSpaceEquiv n D₀).symm ⟨fs.get (idxCast u) p l,
         (mem_restrictTotalDegree _ _ _).mpr (hDegNorm (idxCast u) l).1⟩)
  have hPuMem : p_u ∈ K_u := by
    refine ⟨hHX, fun u _ l _ => ?_⟩
    have hPosU : 0 < M_grade (idxCast u) := hMgPos (idxCast u)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hPosU.le)]
    have hNorm : ‖(cutSpaceEquiv n D₀).symm ⟨fs.get (idxCast u) p l,
        (mem_restrictTotalDegree _ _ _).mpr (hDegNorm (idxCast u) l).1⟩‖ =
        polyCutNorm D₀ (fs.get (idxCast u) p l) := rfl
    rw [hNorm]
    exact (inv_mul_le_iff₀ hPosU).mpr (by simpa only [mul_one] using (hDegNorm (idxCast u) l).2)
  have hHpu : H_u p_u = H p := hessVecToSymMatrix_of_symm (H p) hSymm
  have hξpu : ξ_u p_u = ξ p := rfl
  let kOrd : ℕ := v.1.2.val
  have hkLeQ : kOrd ≤ Q := Nat.lt_succ_iff.mp v.1.2.isLt
  let u_cast : Fin fs_u.length × Fin 3 :=
    (⟨(idxCast.symm uSlot).val, by simp only [fs_u, List.length_ofFn]; exact (idxCast.symm uSlot).isLt⟩, v.1.1.2)
  have hColScale (l : Fin n) : fs.get uSlot p l = C (M_u : ℂ) * (fs_u.get u_cast.1 p_u l) := by
    have hGet : fs_u.get u_cast.1 p_u l = univPolyCol (idxCast.symm uSlot) p_u l := by simp [fs_u, u_cast]
    rw [hGet]
    dsimp only [univPolyCol, p_u]
    rw [idxCast.apply_symm_apply, ← Complex.coe_smul M_u⁻¹, map_smul, Submodule.coe_smul_of_tower,
      LinearEquiv.apply_symm_apply, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    have hInv : (M_u : ℂ) * ((M_u⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hMuPos.ne', Complex.ofReal_one]
    rw [hInv, map_one, one_mul]
  have hDerivBd (t : Fin n → Fin (cap + 1)) :
      ‖iteratedFDeriv ℝ kOrd (fun x => (rows v.1.1 a (p, x)).coeff (boundedMomentExponent cap t)) (z p)‖ ≤
        ((b : ℝ) ^ kOrd)⁻¹ * (2 * (M_u * W_u)) := by
    let fRe : E n → ℝ := fun x =>
      ((rows v.1.1 a (p, x)).coeff (boundedMomentExponent cap t)).re
    let fIm : E n → ℝ := fun x =>
      ((rows v.1.1 a (p, x)).coeff (boundedMomentExponent cap t)).im
    have hPart (ri : Bool) :
        let f_vec : E n → E (criticalDim n) := fun y =>
          WithLp.toLp 2 (fun c => primaryQuadrature ri ((rows v.1.1 c (p, y)).coeff (boundedMomentExponent cap t)))
        ContDiffAt ℝ ∞ f_vec (z p) ∧
        (b : ℝ) ^ kOrd * ‖iteratedFDeriv ℝ kOrd (fun y => (f_vec y) a) (z p)‖ ≤ M_u * W_u := by
      intro f_vec
      have hU := hRowsU b μ hm hμ1 «G» frame strength O Z opO hZO R₀ R_B F₀ E₁ hGeo hHess hSyn
        p_u hPuMem u_cast t ri
      have hSc := ForcingJet.scale opO hZO M_u hU
      rw [abs_of_pos hMuPos] at hSc
      have hCong : ForcingJet (Q + 1) b O Z f_vec (M_u * W_u) :=
        ForcingJet.congr opO hZO hSc (fun y _ => by
          ext c
          have hRowC : rows v.1.1 c (p, y) =
              C (M_u : ℂ) * markedReceiverRow basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ c u_cast.2 (p_u, y) := by
            have h1 := univ_markedReceiverRow_smul_C basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ c u_cast.2 (M_u : ℂ) (p_u, y)
            rw [← h1]; dsimp only [rows, markedReceiverRow, nativeReceiverPolynomial, receiverPolynomial]
            rw [hHpu, hξpu]; simp_rw [← hColScale]; rfl
          change primaryQuadrature ri ((rows v.1.1 c (p, y)).coeff (boundedMomentExponent cap t)) =
            M_u * primaryQuadrature ri ((markedReceiverRow basis j μ «G» frame strength H_u ξ_u (fs_u.get u_cast.1) D₀ c u_cast.2 (p_u, y)).coeff (boundedMomentExponent cap t))
          rw [hRowC, coeff_C_mul]
          cases ri <;> simp [primaryQuadrature])
      have hAt : ContDiffAt ℝ ∞ f_vec (z p) := hCong.smooth.contDiffAt (opO.mem_nhds (hZO hzP))
      refine ⟨hAt, ?_⟩
      let pr : E (criticalDim n) →L[ℝ] ℝ := EuclideanSpace.proj a
      have hComp := pr.iteratedFDeriv_comp_left (f := f_vec) hAt (i := kOrd) (by simp)
      have hOp : ‖pr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        dsimp only [pr]; rw [one_mul]; exact PiLp.norm_apply_le v a
      have hLe : ‖iteratedFDeriv ℝ kOrd (fun y => (f_vec y) a) (z p)‖ ≤ ‖iteratedFDeriv ℝ kOrd f_vec (z p)‖ := by
        change ‖iteratedFDeriv ℝ kOrd (pr ∘ f_vec) (z p)‖ ≤ _
        rw [hComp]
        calc
          ‖pr.compContinuousMultilinearMap (iteratedFDeriv ℝ kOrd f_vec (z p))‖
              ≤ ‖pr‖ * ‖iteratedFDeriv ℝ kOrd f_vec (z p)‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ kOrd f_vec (z p)‖ := mul_le_mul_of_nonneg_right hOp (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ kOrd f_vec (z p)‖ := one_mul _
      exact (mul_le_mul_of_nonneg_left hLe (pow_nonneg b.property.le kOrd)).trans
        (hCong.budget.2.2 kOrd (by omega) (z p) hzP)
    have hRe := hPart false
    have hIm := hPart true
    let L_im : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
    have hFunEq : (fun x => (rows v.1.1 a (p, x)).coeff (boundedMomentExponent cap t)) =
        (Complex.ofRealCLM ∘ fRe) + (L_im ∘ fIm) := by
      funext x
      simp only [Pi.add_apply, Function.comp_apply, L_im, _root_.smul_apply, fRe, fIm,
        Complex.ofRealCLM_apply, smul_eq_mul, mul_comm Complex.I, Complex.re_add_im]
    have hReAt : ContDiffAt ℝ ∞ fRe (z p) :=
      ((EuclideanSpace.proj a : E (criticalDim n) →L[ℝ] ℝ).contDiff.contDiffAt.comp (z p) hRe.1)
    have hImAt : ContDiffAt ℝ ∞ fIm (z p) :=
      ((EuclideanSpace.proj a : E (criticalDim n) →L[ℝ] ℝ).contDiff.contDiffAt.comp (z p) hIm.1)
    have hReD : ‖iteratedFDeriv ℝ kOrd (Complex.ofRealCLM ∘ fRe) (z p)‖ ≤ ((b : ℝ) ^ kOrd)⁻¹ * (M_u * W_u) := by
      rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hReAt (i := kOrd) (by simp)]
      have h1 : ‖Complex.ofRealCLM.compContinuousMultilinearMap (iteratedFDeriv ℝ kOrd fRe (z p))‖ ≤
          ‖iteratedFDeriv ℝ kOrd fRe (z p)‖ := by
        calc
          _ ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ kOrd fRe (z p)‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ kOrd fRe (z p)‖ :=
            mul_le_mul_of_nonneg_right (by rw [Complex.ofRealCLM_norm]) (norm_nonneg _)
          _ = _ := one_mul _
      exact h1.trans ((le_inv_mul_iff₀ (pow_pos b.property kOrd)).mpr (by
        simpa only [fRe, primaryQuadrature, Bool.false_eq_true, ↓reduceIte, Complex.reCLM_apply] using hRe.2))
    have hImD : ‖iteratedFDeriv ℝ kOrd (L_im ∘ fIm) (z p)‖ ≤
        ((b : ℝ) ^ kOrd)⁻¹ * (M_u * W_u) := by
      have hLnorm : ‖L_im‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
        simp [L_im]
      rw [L_im.iteratedFDeriv_comp_left hImAt (i := kOrd) (by simp)]
      have h1 : ‖L_im.compContinuousMultilinearMap (iteratedFDeriv ℝ kOrd fIm (z p))‖ ≤
          ‖iteratedFDeriv ℝ kOrd fIm (z p)‖ := by
        calc
          _ ≤ ‖L_im‖ * ‖iteratedFDeriv ℝ kOrd fIm (z p)‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ kOrd fIm (z p)‖ := mul_le_mul_of_nonneg_right hLnorm (norm_nonneg _)
          _ = _ := one_mul _
      exact h1.trans ((le_inv_mul_iff₀ (pow_pos b.property kOrd)).mpr (by
        simpa only [fIm, primaryQuadrature, ↓reduceIte, Complex.imCLM_apply] using hIm.2))
    have hReAtK : ContDiffAt ℝ kOrd (Complex.ofRealCLM ∘ fRe) (z p) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (z p) hReAt).of_le (by simp)
    have hImAtK : ContDiffAt ℝ kOrd (L_im ∘ fIm) (z p) :=
      (L_im.contDiff.contDiffAt.comp (z p) hImAt).of_le (by simp)
    rw [hFunEq, iteratedFDeriv_add_apply hReAtK hImAtK]
    calc
      ‖iteratedFDeriv ℝ kOrd (Complex.ofRealCLM ∘ fRe) (z p) +
          iteratedFDeriv ℝ kOrd (L_im ∘ fIm) (z p)‖
          ≤ ‖iteratedFDeriv ℝ kOrd (Complex.ofRealCLM ∘ fRe) (z p)‖ +
              ‖iteratedFDeriv ℝ kOrd (L_im ∘ fIm) (z p)‖ := norm_add_le _ _
      _ ≤ ((b : ℝ) ^ kOrd)⁻¹ * (M_u * W_u) + ((b : ℝ) ^ kOrd)⁻¹ * (M_u * W_u) := add_le_add hReD hImD
      _ = ((b : ℝ) ^ kOrd)⁻¹ * (2 * (M_u * W_u)) := by ring
  have hRaw := norm_frozenRow_coeff_le cap kOrd (fun x => rows v.1.1 a (p, x)) (z p)
    (((b : ℝ) ^ kOrd)⁻¹ * (2 * (M_u * W_u)))
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg b.property.le kOrd))
      (mul_nonneg (by norm_num) (mul_nonneg hMuPos.le hWu))) hDerivBd
    (boundedMomentExponent (n * cap + Q) v.2)
  have hFac : (n : ℝ) ^ kOrd / (kOrd.factorial : ℝ) ≤ (max 1 (n : ℝ)) ^ Q := by
    have h1 : (1 : ℝ) ≤ (kOrd.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos kOrd
    have h2 : (n : ℝ) ^ kOrd ≤ (max 1 (n : ℝ)) ^ Q :=
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (le_max_right 1 (n : ℝ)) kOrd).trans
        (pow_le_pow_right₀ (le_max_left 1 (n : ℝ)) hkLeQ)
    exact (div_le_self (pow_nonneg (Nat.cast_nonneg n) kOrd) h1).trans h2
  calc
    (b : ℝ) ^ kOrd * ‖nativeTaylorCoefficient Q cap rows z p v a‖
        ≤ (b : ℝ) ^ kOrd * (((cap + 1 : ℝ) ^ n * ((n : ℝ) ^ kOrd / (kOrd.factorial : ℝ))) *
            (((b : ℝ) ^ kOrd)⁻¹ * (2 * (M_u * W_u)))) :=
          mul_le_mul_of_nonneg_left hRaw (pow_nonneg b.property.le kOrd)
    _ = ((cap + 1 : ℝ) ^ n * ((n : ℝ) ^ kOrd / (kOrd.factorial : ℝ)) * (2 * W_u)) * M_u := by
          field_simp [(pow_pos b.property kOrd).ne']
    _ ≤ ((cap + 1 : ℝ) ^ n * (max 1 (n : ℝ)) ^ Q * (2 * W_u)) * M_u := by
          have hnn : 0 ≤ (cap + 1 : ℝ) ^ n := by positivity
          have hnn2 : 0 ≤ 2 * W_u := by positivity
          have h3 : (cap + 1 : ℝ) ^ n * ((n : ℝ) ^ kOrd / (kOrd.factorial : ℝ)) * (2 * W_u) ≤
              (cap + 1 : ℝ) ^ n * (max 1 (n : ℝ)) ^ Q * (2 * W_u) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFac hnn) hnn2
          exact mul_le_mul_of_nonneg_right h3 hMuPos.le

/-- **Pure Stage-A `compactMarkBox` Membership for Grade-Flattened `globalNativeTaylorMark`**:
When `0 < d ≤ b ≤ 1`, `((d : ℝ) / b) * (1 + gap⁻¹) ≤ 1`, and `b^k * ‖nativeTaylorCoefficient‖ ≤ C_mark * C_hist * (1 + gap⁻¹)^posGrade`,
the flattened mark `flattenPolynomialMark (nativeSlotGrade ...) (globalNativeTaylorMark ... (d / b, p))`
lies inside ONE **100% pure Stage-A `compactMarkBox`** with ZERO `b⁻¹` and ZERO `gap⁻¹`! -/
theorem flattenGlobalNativeTaylorMark_mem_compactMarkBox
    {n : ℕ} {J P : Type*} [Fintype J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Q cap : ℕ) {K Ω : Set P} (T : NativeMaterialBuffer K Ω)
    (rows : J → Fin (criticalDim n) → P × E n → MvPolynomial (Fin n) ℂ)
    (z : P → E n) (grade shift : J → ℕ)
    (buf weight : P → ℝ) (ξ : P → StrongDual ℝ (E n)) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (M_wt M_H c_pd M_ξ M_base : ℝ)
    (hMwt : 0 ≤ M_wt) (hMH : 0 ≤ M_H) (hMξ : 0 ≤ M_ξ) (hMb : 0 ≤ M_base)
    (d b : Pos) (hdb : (d : ℝ) ≤ (b : ℝ)) (hb1 : (b : ℝ) ≤ 1)
    (gap : ℝ) (hgap : 0 < gap) (hPair : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1)
    (p : P) (hp : p ∈ K)
    (hBuf : buf p = (b : ℝ)) (hWt : |weight p| ≤ M_wt) (hSymm : (H p).transpose = H p)
    (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ)
    (hCoeff : ∀ u : NativeFrozenSlot J n cap Q, ∀ a : Fin (criticalDim n),
      (b : ℝ) ^ u.1.2.val * ‖nativeTaylorCoefficient Q cap rows z p u a‖ ≤
        M_base * (1 + gap⁻¹) ^ (grade u.1.1)) :
    let m := globalNativeTaylorMark Q cap T rows z grade buf weight ξ H ((d : ℝ) / (b : ℝ), p)
    let m_flat := flattenPolynomialMark (nativeSlotGrade (n := n) cap Q shift) m
    polynomialMarkToParam m_flat ∈
      compactMarkBox (Fin (Fintype.card (NativeFrozenSlot J n cap Q))) n
        1 M_wt M_ξ M_H c_pd M_H (Real.sqrt (criticalDim n : ℝ) * M_base) := by
  intro m m_flat
  have hpBody : p ∈ T.body := T.includes hp
  have hExt (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) :
      T.extend f p = f p := (T.extend_germ f hpBody).self_of_nhds
  have hdbNN : 0 ≤ (d : ℝ) / (b : ℝ) := div_nonneg d.property.le b.property.le
  have hdb1 : (d : ℝ) / (b : ℝ) ≤ 1 := (div_le_one b.property).mpr hdb
  have hd1 : (d : ℝ) ≤ 1 := hdb.trans hb1
  have hWidthEq : m.width = (d : ℝ) := by
    change ((d : ℝ) / (b : ℝ)) * T.extend buf p = (d : ℝ)
    rw [hExt ℝ buf, hBuf, div_mul_cancel₀ _ b.property.ne']
  -- Reuse `globalNativeTaylorMark_mem_compactMarkBox` for the non-coefficient coordinates
  let M_raw : ℝ := ∑ u : NativeFrozenSlot J n cap Q, ∑ a : Fin (criticalDim n),
    ‖nativeTaylorCoefficient Q cap rows z p u a‖
  have hBase := globalNativeTaylorMark_mem_compactMarkBox Q cap T
    rows z grade buf weight ξ H M_wt M_H c_pd M_ξ M_raw hMwt hMH hMξ
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    ((d : ℝ) / (b : ℝ)) (by rwa [abs_of_nonneg hdbNN]) p hp
    (by rw [hBuf, abs_of_pos b.property]; exact hb1) hWt hSymm hHX
    (fun u a => (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u)))
  have hCoeffPart (im : Bool) :
      ‖if im then m_flat.imagCoeff else m_flat.realCoeff‖ ≤ Real.sqrt (criticalDim n : ℝ) * M_base := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro u
    let v := (Fintype.equivFin (NativeFrozenSlot J n cap Q)).symm u
    have hSlotEq : nativeSlotGrade (n := n) cap Q shift u = shift v.1.1 + v.1.2.val := rfl
    have hFactorLe (a : Fin (criticalDim n)) :
        |(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| * |((d : ℝ) / (b : ℝ)) ^ (grade v.1.1)| *
          ‖channelRead im (nativeTaylorCoefficient Q cap rows z p v a)‖ ≤ M_base := by
      rw [abs_of_nonneg (pow_nonneg d.property.le _), abs_of_nonneg (pow_nonneg hdbNN _)]
      have hReadLe : ‖channelRead im (nativeTaylorCoefficient Q cap rows z p v a)‖ ≤
          ‖nativeTaylorCoefficient Q cap rows z p v a‖ := by
        cases im
        · exact Complex.abs_re_le_norm _
        · exact Complex.abs_im_le_norm _
      have hDshift : (d : ℝ) ^ shift v.1.1 ≤ 1 := pow_le_one₀ d.property.le hd1
      have hDratio : ((d : ℝ) / (b : ℝ)) ^ v.1.2.val ≤ 1 := pow_le_one₀ hdbNN hdb1
      have hPairPow : (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ grade v.1.1 ≤ 1 :=
        pow_le_one₀ (by positivity) hPair
      have hDecomp : (d : ℝ) ^ (shift v.1.1 + v.1.2.val) =
          (d : ℝ) ^ shift v.1.1 * ((d : ℝ) / (b : ℝ)) ^ v.1.2.val * (b : ℝ) ^ v.1.2.val := by
        rw [pow_add, div_pow]
        field_simp [(pow_pos b.property v.1.2.val).ne']
      calc
        (d : ℝ) ^ (shift v.1.1 + v.1.2.val) * ((d : ℝ) / (b : ℝ)) ^ grade v.1.1 *
            ‖channelRead im (nativeTaylorCoefficient Q cap rows z p v a)‖
            ≤ (d : ℝ) ^ (shift v.1.1 + v.1.2.val) * ((d : ℝ) / (b : ℝ)) ^ grade v.1.1 *
                ‖nativeTaylorCoefficient Q cap rows z p v a‖ :=
              mul_le_mul_of_nonneg_left hReadLe
                (mul_nonneg (pow_nonneg d.property.le _) (pow_nonneg hdbNN _))
        _ = (d : ℝ) ^ shift v.1.1 * ((d : ℝ) / (b : ℝ)) ^ v.1.2.val *
              ((d : ℝ) / (b : ℝ)) ^ grade v.1.1 *
              ((b : ℝ) ^ v.1.2.val * ‖nativeTaylorCoefficient Q cap rows z p v a‖) := by
              rw [hDecomp]; ring
        _ ≤ 1 * 1 * ((d : ℝ) / (b : ℝ)) ^ grade v.1.1 *
              (M_base * (1 + gap⁻¹) ^ grade v.1.1) := by
              have h1 : (d : ℝ) ^ shift v.1.1 * ((d : ℝ) / (b : ℝ)) ^ v.1.2.val ≤ 1 * 1 :=
                mul_le_mul hDshift hDratio (pow_nonneg hdbNN _) zero_le_one
              have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hdbNN (grade v.1.1))
              exact mul_le_mul h2 (hCoeff v a)
                (mul_nonneg (pow_nonneg b.property.le _) (norm_nonneg _))
                (mul_nonneg (mul_nonneg zero_le_one zero_le_one) (pow_nonneg hdbNN _))
        _ = M_base * (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ grade v.1.1 := by
              rw [one_mul, one_mul, mul_pow]; ring
        _ ≤ M_base * 1 := mul_le_mul_of_nonneg_left hPairPow hMb
        _ = M_base := mul_one M_base
    have hVecSq :
        (|(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| * |((d : ℝ) / (b : ℝ)) ^ (grade v.1.1)| *
          ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead im (nativeTaylorCoefficient Q cap rows z p v a))‖) ^ 2 ≤
        (Real.sqrt (criticalDim n : ℝ) * M_base) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      calc
        ∑ a : Fin (criticalDim n),
            |(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| ^ 2 *
            |((d : ℝ) / (b : ℝ)) ^ grade v.1.1| ^ 2 *
              ‖channelRead im (nativeTaylorCoefficient Q cap rows z p v a)‖ ^ 2
            = ∑ a : Fin (criticalDim n),
                (|(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| * |((d : ℝ) / (b : ℝ)) ^ grade v.1.1| *
                  ‖channelRead im (nativeTaylorCoefficient Q cap rows z p v a)‖) ^ 2 :=
              Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ _a : Fin (criticalDim n), M_base ^ 2 :=
              Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity) (hFactorLe a) 2
        _ = (criticalDim n : ℝ) * M_base ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVec :
        |(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| * |((d : ℝ) / (b : ℝ)) ^ (grade v.1.1)| *
          ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead im (nativeTaylorCoefficient Q cap rows z p v a))‖ ≤
        Real.sqrt (criticalDim n : ℝ) * M_base := by
      have hL0 : 0 ≤ |(d : ℝ) ^ (shift v.1.1 + v.1.2.val)| * |((d : ℝ) / (b : ℝ)) ^ (grade v.1.1)| *
          ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
            channelRead im (nativeTaylorCoefficient Q cap rows z p v a))‖ := by positivity
      have hR0 : 0 ≤ Real.sqrt (criticalDim n : ℝ) * M_base :=
        mul_nonneg (Real.sqrt_nonneg (criticalDim n : ℝ)) hMb
      nlinarith [hVecSq, hL0, hR0]
    cases im <;>
    · change ‖m.width ^ (nativeSlotGrade (n := n) cap Q shift u) •
          (((d : ℝ) / (b : ℝ)) ^ grade v.1.1 • T.extend (fun m' => (WithLp.toLp 2
            (fun a : Fin (criticalDim n) => channelRead _ (nativeTaylorCoefficient Q cap rows z m' v a)) :
              E (criticalDim n))) p)‖ ≤ _
      rw [hWidthEq, hSlotEq, hExt (E (criticalDim n)), norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
      exact hVec
  exact ⟨hBase.1, hBase.2.1,
    ⟨by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, Bool.false_eq_true, ↓reduceIte] using hCoeffPart false,
     by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, ↓reduceIte] using hCoeffPart true⟩⟩

end UniversalFrozenCoeff

#print axioms flattenPolynomialMark_polynomial
#print axioms flattenPolynomialMark_chartAmplitude
#print axioms flattenPolynomialMark_windowDifference
#print axioms univGrowingMenu_flat_material_eq
#print axioms exists_universal_markedReceiver_frozenCoeff_price
#print axioms flattenGlobalNativeTaylorMark_mem_compactMarkBox

end CriticalEmbedding.Feedback.Neon2MainTransportMarkBox
