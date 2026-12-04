import CriticalEmbedding.Installation.TangentPrimitive
import CriticalEmbedding.Installation.TangentGramJets
import CriticalEmbedding.Installation.NativePhaseJets
import CriticalEmbedding.Installation.NativeResidual

/-! # Native budgets for the physical sine tangent primitive

The graph differential and the matched covector are supplied separately to
the actual dual tangent lift. The constant for the product with a periodic
phase factor is obtained before selecting the physical dilation, the angle,
the defect scale, or the observed window.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace CriticalEmbedding.Installation.TangentProfileBudget

open FirstJetClass DonorGramJets TangentPrimitive TangentGramJets NormalStrain

variable {n N : ℕ}
local notation "Xn" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- A budget for the actual sine primitive from the three original fields.
The numerical constant is selected before the local graph and phase. -/
theorem exists_uniform_sine_position_budget (grade : ℕ) (B a M R H : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∃ K ≥ 0, ∀ (O : Set Xn), IsOpen O → ∀ (P : Xn → V) (ξ : Xn → StrongDual ℝ Xn) (θ : Xn → ℝ),
      ContDiffOn ℝ ∞ P O → ContDiffOn ℝ ∞ ξ O → ContDiffOn ℝ ∞ θ O →
      (∀ y ∈ O, fderiv ℝ P y ∈ firstJets B a) →
      WeightedJetBound grade nativeScale O (fderiv ℝ P) M →
      WeightedJetBound grade nativeScale O ξ R →
      WeightedJetBound grade nativeScale O (fun y => Real.sin (θ y)) H →
      ContDiffOn ℝ ∞ (sinePosition P ξ θ) O ∧
      WeightedJetBound grade nativeScale O (sinePosition P ξ θ) K := by
  obtain ⟨L,hL,hlift⟩ := exists_dualTangentLift_field_jet_bound (D := Xn) (X := Xn) (Y := V)
    B a M R ha hM hR grade
  refine ⟨2^grade * H * L, by positivity, ?_⟩
  intro O hO P ξ θ hP hξ hθ hclass hd hξb hsb
  have hdp : ContDiffOn ℝ ∞ (fderiv ℝ P) O := hP.fderiv_of_isOpen hO (by simp)
  obtain ⟨hc,hcb⟩ := hlift O hO (fderiv ℝ P) ξ hdp hξ hclass 1 zero_lt_one hd.2 hξb.2
  have hs : ContDiffOn ℝ ∞ (fun y => Real.sin (θ y)) O := Real.contDiff_sin.comp_contDiffOn hθ
  refine ⟨hs.smul hc, by positivity, ?_⟩
  intro j hj x hx
  have h := norm_iteratedFDerivWithin_smul_le hs hc hO.uniqueDiffOn hx (n := j) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hO hx] at h
  simp only [one_pow, one_mul]
  apply h.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*H*L := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      have hsi : ‖iteratedFDeriv ℝ i (fun y => Real.sin (θ y)) x‖ ≤ H := by
        simpa using hsb.2 i (hij.trans hj) x hx
      have hli : ‖iteratedFDeriv ℝ (j-i) (coefficient P ξ) x‖ ≤ L := by
        change ‖iteratedFDeriv ℝ (j-i) (fun y => dualTangentLift (fderiv ℝ P y) (ξ y)) x‖ ≤ L
        simpa using hcb (j-i) ((Nat.sub_le _ _).trans hj) x hx
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsi (by positivity)) hli
        (norm_nonneg _) (mul_nonneg (by positivity) hH)
    _ = 2^j*H*L := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hH) hL

private theorem affine_native_field_budget {X G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (grade : ℕ) (O : Set X) (f : X → G) (c : X) (s : {r : ℝ // 0 < r}) (M : ℝ)
    (hM : 0 ≤ M) (h : ∀ j ≤ grade, ∀ y ∈ O,
      (s : ℝ)^j * ‖iteratedFDeriv ℝ j f (c + (s : ℝ) • y)‖ ≤ M) :
    WeightedJetBound grade nativeScale O (fun y => f (c + (s : ℝ) • y)) M := by
  refine ⟨hM, ?_⟩
  intro j hj y hy
  have he := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at he
  rw [he, norm_smul, Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  simpa using h j hj y hy

/-- The native phase is the actual rescaled fixed potential with an arbitrary
offset. The old graph's jet and the material covector are evaluated at the
same physical point. After the budgets have been fixed, the chart center,
width, accumulated main profile, and scale mu can all vary. -/
theorem exists_physical_sine_gram_budget (J : ℕ) (φ : Xn → ℝ) {K Ω : Set Xn}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (B a M R A : ℝ) (ha : 0 < a) (hM : 0 ≤ M) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    ∃ H ≥ 0, ∃ G ≥ 0, ∀ (angle : ℝ) (c : Xn) (s : {t : ℝ // 0 < t}), (s : ℝ) ≤ 1 →
      ∀ (P : Xn → V) (p : Xn → StrongDual ℝ Xn) (U : Set Xn), IsOpen U →
      ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ p Ω → (∀ y ∈ U, c + (s : ℝ) • y ∈ K) →
      (∀ y ∈ U, fderiv ℝ P (c + (s : ℝ) • y) ∈ firstJets B a) →
      (∀ j ≤ J+1, ∀ y ∈ U, (s : ℝ)^j * ‖iteratedFDeriv ℝ j (fderiv ℝ P) (c + (s : ℝ) • y)‖ ≤ M) →
      (∀ j ≤ J+1, ∀ y ∈ U, (s : ℝ)^j * ‖iteratedFDeriv ℝ j p (c + (s : ℝ) • y)‖ ≤ R) →
      let Pₙ := nativePosition P c s
      let ξ := fun y => p (c + (s : ℝ) • y)
      let θ := fun y => angle + nativePhase φ c s y
      let W := sinePosition Pₙ ξ θ
      ContDiffOn ℝ ∞ W U ∧ WeightedJetBound (J+1) nativeScale U W H ∧
      ∀ (Z : Xn → V), ContDiffOn ℝ (J+1 : ℕ) Z U → WeightedJetBound (J+1) nativeScale U Z A →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 →
        WeightedJetBound J nativeScale U (dividedChange Z W μ) (μ*G) ∧
        ∀ v w : Xn, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        WeightedJetBound J nativeScale U (fun x =>
          (coordinateGram (μ • Z + μ^2 • W) x v w - coordinateGram (μ • Z) x v w) / μ^2) (μ*G) := by
  obtain ⟨Hphase,hHphase,hphase⟩ := exists_native_sin_weightedJetBound φ hK hΩ hKΩ hφ (J+1)
  obtain ⟨H,hH,hprod⟩ := exists_uniform_sine_position_budget (n := n) (N := N) (J+1)
    B a M R Hphase ha hM hR hHphase.le
  let G := 2^J * (2*A*H + H^2)
  refine ⟨H, hH, G, by dsimp only [G]; positivity, ?_⟩
  intro angle c s hs P p U hU hP hp hbuf hclass hd hpjet Pₙ ξ θ W
  let point := fun y : Xn => c + (s : ℝ) • y
  have hpoint : ContDiff ℝ ∞ point := by
    dsimp only [point]
    fun_prop
  have hmap : MapsTo point U Ω := fun y hy => hKΩ (hbuf y hy)
  have hPs : ContDiffOn ℝ ∞ Pₙ U := by
    change ContDiffOn ℝ ∞ (fun y => (s : ℝ)⁻¹ • (P (point y) - P c)) U
    exact ((hP.comp hpoint.contDiffOn hmap).sub (contDiffOn_const (c := P c))).const_smul ((s : ℝ)⁻¹)
  have hξs : ContDiffOn ℝ ∞ ξ U := hp.comp hpoint.contDiffOn hmap
  obtain ⟨hθs,hsine⟩ := hphase angle c s nativeScale hs le_rfl U hbuf
  have he (y : Xn) (hy : y ∈ U) : fderiv ℝ Pₙ y = fderiv ℝ P (point y) :=
    fderiv_nativePosition P c s y ((hP.contDiffAt (hΩ.mem_nhds (hmap hy))).differentiableAt (by simp))
  have hderiv := affine_native_field_budget (J+1) U (fderiv ℝ P) c s M hM hd
  have hPjet : WeightedJetBound (J+1) nativeScale U (fderiv ℝ Pₙ) M := by
    refine ⟨hM, ?_⟩
    intro j hj y hy
    have hnear : fderiv ℝ Pₙ =ᶠ[𝓝 y] fun z => fderiv ℝ P (point z) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) he
    rw [(hnear.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hderiv.2 j hj y hy
  obtain ⟨hw,hwb⟩ := hprod U hU Pₙ ξ θ hPs hξs hθs (fun y hy => (he y hy) ▸ hclass y hy)
    hPjet (affine_native_field_budget (J+1) U p c s R hR hpjet) hsine
  refine ⟨hw, hwb, ?_⟩
  intro Z hZ hZb μ hμ hμ1
  have hW : ContDiffOn ℝ (J+1 : ℕ) W U := hw.of_le (by simp)
  exact ⟨dividedChange_native_jets J U U hU (fun _ h => h) Z W A H μ hμ hμ1 hZ hW hZb hwb,
    fun v w hv hw' => dividedMetric_native_jets J U U hU (fun _ h => h) Z W A H μ hμ hμ1
      hZ hW hZb hwb v w hv hw'⟩

end CriticalEmbedding.Installation.TangentProfileBudget
