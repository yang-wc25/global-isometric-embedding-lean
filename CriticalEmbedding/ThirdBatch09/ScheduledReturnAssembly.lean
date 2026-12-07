import CriticalEmbedding.ThirdBatch09.ScheduledChartJets
import CriticalEmbedding.Endpoint.ScheduledNativeSeries

noncomputable section
open Filter Manifold Bundle Topology Set IsManifold GlobalEmbedding.Offline
open scoped ContDiff NNReal ENNReal
namespace CriticalEmbedding.ThirdBatch09
open Convergence Correction.Phase1

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "IM" => 𝓘(ℝ, E n)
local notation "V" => E (criticalDim n)
local notation "IV" => 𝓘(ℝ, V)

theorem scheduled_embedding_of_same_return_estimates {S : Type v}
    (g auxiliary : Reference.Draft.Metric n M)
    (entry : ℕ → ℕ) (he : StrictMono entry) (hz : entry 0 = 0) (state : ℕ → S)
    (position : S → M → V) (move : ℕ → S → S → M → V)
    (hstep : ∀ j x, position (state (j + 1)) x = position (state j) x +
      move (stageIndex entry j) (state j) (state (j + 1)) x)
    (h C quota : ℕ → ℝ) (h0 : 0 < h 0) (h1 : h 0 < 1)
    (hnext : ∀ j, h (j + 1) = h j ^ (65 / 32 : ℝ))
    (hC : ∀ r, 0 ≤ C r) (hquota : Summable quota)
    (quotaAtEntry : ∀ r, C r * h (entry r) ^ (1 / 3 : ℝ) /
      (1 - h (entry r) ^ ((1 / 3 : ℝ) * (65 / 32 - 1))) ≤ quota r)
    (s : {r : ℝ // 0 < r}) (μ : ℝ) (hμ : 0 < μ)
    (returnMap Fstar Wold : ℕ → M → V)
    (D : ℕ → SymmetricTensorSection (I := IM) (M := M))
    (pair : ℕ → (M → V) × SymmetricTensorSection (I := IM) (M := M))
    (hmove : ∀ j, move (stageIndex entry j) (state j) (state (j + 1)) = μ • returnMap j)
    (hinstalled : ∀ j, position (state j) = Fstar j + μ • ((s : ℝ) • Wold j))
    (hbar : ∀ j, ContMDiff IM IV ∞ (Fstar j + μ • ((s : ℝ) • (pair j).1)))
    (herr : ∀ j, ContMDiff IM IV ∞ (((s : ℝ) • Wold j) - (s : ℝ) • (pair j).1))
    (material : M → OpenPartialHomeomorph M (E n))
    (hmaterial : ∀ x, material x ∈ maximalAtlas IM ∞ M) (hx : ∀ x, x ∈ (material x).source)
    (native : M → ℕ → E n → V) (c : M → E n) (P O : M → Set (E n))
    (hP : ∀ x, IsOpen (P x)) (hPx : ∀ x, material x x ∈ P x) (hO : ∀ x, IsOpen (O x))
    (hscale : ∀ x, MapsTo (fun z ↦ (s : ℝ)⁻¹ • (z - c x)) (P x) (O x))
    (hnative : ∀ x j, ContDiffOn ℝ ∞ (native x j) (O x))
    (hid : ∀ x j, EqOn (returnMap j ∘ (material x).symm)
      (fun z ↦ (s : ℝ) • native x j ((s : ℝ)⁻¹ • (z - c x))) (P x))
    (β : ℕ → ℝ) (hβpos : ∀ r, 0 < β r) (hβ : ∀ r, 2 * β r ≤ blockExponent r / 4096)
    (hvalue : ∀ x j, ∀ z ∈ O x, ‖native x j z‖ ≤ C (stageIndex entry j) * h j ^ (2 / 5 : ℝ))
    (hvelocity : ∀ x j, ∀ z ∈ O x,
      let r := stageIndex entry j
      NativeVelocityTable (Checks.outputGrade (blockExponent (r + 1)) + 2)
        (O x) z (h j ^ (blockExponent r + 2 * β r)) (native x j) (C r * h j ^ (2 / 5 : ℝ)))
    (hin : ∀ j x, (μ ^ 2)⁻¹ • Installation.originalResidual g (position (state j)) x =
      h j • (D j).val x)
    (hprices : ∀ x : M, ∀ k l : Fin n, ∃ Λ : ℝ, ∀ᶠ j in atTop,
      let e := material x
      let z := e x
      let v := EuclideanSpace.single k (1 : ℝ)
      let w := EuclideanSpace.single l (1 : ℝ)
      let r := stageIndex entry j
      let m := Checks.outputGrade (blockExponent r)
      let ε := blockExponent r / 2048
      let uIn := h j ^ incomingExponent (stageIndex entry) β j
      let Fbar := Fstar j + μ • ((s : ℝ) • (pair j).1)
      let Werr := ((s : ℝ) • Wold j) - (s : ℝ) • (pair j).1
      let Dbar := (pair j).2
      ContDiffAt ℝ (0 : ℕ) (chartBilinCoefficient e (D j).val v w) z ∧
      ContDiffAt ℝ (0 : ℕ) (chartBilinCoefficient e Dbar.val v w) z ∧
      ∃ CT R A : ℝ, 0 ≤ CT ∧ 0 ≤ R ∧ 0 ≤ A ∧
        ‖chartBilinCoefficient e ((D j).val - Dbar.val) v w z‖ ≤ CT * h j ^ (ε * (m : ℝ)) ∧
        ‖chartBilinCoefficient e (comparisonResidual (I := IM) (h j) μ Dbar Fbar (returnMap j)) v w z‖ ≤
          R * h j ^ (2 + 1/8 : ℝ) ∧
        ‖fderiv ℝ (Werr ∘ (e.symm : E n → M)) z‖ ≤
          A * uIn^2 * h j ^ (ε * ((m + 2 : ℕ) : ℝ)) ∧
        (CT + R + 2 * (‖v‖ * ‖w‖) * (2 : ℝ)^m * A * C r) * h j ^ (1/64 : ℝ) ≤ Λ)
    {a : ℕ} (project : V →L[ℝ] E a) (ρ : ℝ)
    (derivativeCost : ℕ → ℝ≥0) (valueCost : ℕ → ℝ)
    (budgets : Endpoint.AmbientIncrementBudgets auxiliary
      (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) ρ derivativeCost valueCost)
    {cb db : ℝ} :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    Reference.Draft.heightMargins (fun x ↦ project (position (state 0) x))
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    ‖project‖ * ρ < cb → 2 * (‖project‖ * ρ) < db →
    let P := fun x ↦ position (state 0) x +
      ∑' j, move (stageIndex entry j) (state j) (state (j + 1)) x
    ContMDiff IM IV ∞ P ∧ IsEmbedding P ∧
      (∀ x : M, Function.Injective (mfderiv IM IV P x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) P =
        (fun x ↦ (g.inner x).toLinearMap₁₂)
    := by
  let F := fun j ↦ position (state j)
  let Fbar := fun j ↦ Fstar j + μ • ((s : ℝ) • (pair j).1)
  let Werr := fun j ↦ ((s : ℝ) • Wold j) - (s : ℝ) • (pair j).1
  have hdiff (j : ℕ) : F j - Fbar j = μ • Werr j := by
    change position (state j) - (Fstar j + μ • ((s : ℝ) • (pair j).1)) = _
    rw [hinstalled j]
    exact installed_map_difference (Fstar j) ((s : ℝ) • Wold j) ((s : ℝ) • (pair j).1) μ
  have hFs (j : ℕ) : ContMDiff IM IV ∞ (F j) := by
    have heq : F j = μ • Werr j + Fbar j := sub_eq_iff_eq_add.mp (hdiff j)
    rw [heq]
    exact ((show ContDiff ℝ ∞ (fun z : V => μ • z) from
      contDiff_id.const_smul μ).contMDiff.comp (herr j)).add (hbar j)
  have hFstep (j : ℕ) : F (j + 1) = F j + μ • returnMap j := by
    funext x
    simpa only [F, Pi.add_apply, hmove, Pi.smul_apply] using hstep j x
  have hV (j : ℕ) : ContMDiff IM IV ∞ (returnMap j) := by
    have heq : F (j + 1) - F j = μ • returnMap j := by
      rw [hFstep j]
      abel
    have hrec : μ⁻¹ • (F (j + 1) - F j) = returnMap j := by
      rw [heq, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
    rw [← hrec]
    exact (show ContDiff ℝ ∞ (fun z : V => (μ⁻¹ : ℝ) • z) from
      contDiff_id.const_smul (μ⁻¹ : ℝ)).contMDiff.comp ((hFs (j + 1)).sub (hFs j))
  have hpos (j : ℕ) : 0 < h j := by
    rw [amplitude_closed_form h h0 hnext j]
    exact Real.rpow_pos_of_pos h0 _
  have hle (j : ℕ) : h j ≤ 1 := by
    rw [amplitude_closed_form h h0 hnext j]
    exact (Real.rpow_lt_one h0.le h1 (by positivity)).le
  have hscaled (x : M) (j : ℕ) :
      EqOn (move (stageIndex entry j) (state j) (state (j + 1)) ∘ (material x).symm)
        (fun z ↦ ((s : ℝ) * μ) • native x j ((s : ℝ)⁻¹ • (z - c x))) (P x) := by
    rw [hmove j]
    intro z hz
    change μ • (returnMap j ∘ (material x).symm) z = _
    rw [hid x j hz, smul_smul, mul_comm μ (s : ℝ)]
  have hgraded (x : M) := scheduled_chartJets_of_nativeVelocityTables x
    (material x) (hmaterial x) (hx x)
    (fun j ↦ move (stageIndex entry j) (state j) (state (j + 1))) (native x) s μ hμ.le
    (c x) (hP x) (hPx x) (hO x) (hscale x) (hnative x) (hscaled x)
    entry hz he h C β h0 h1 hnext hC (fun r ↦ (hβpos r).le) hβ (hvalue x) (hvelocity x)
  have hfirst (x : M) (j : ℕ) :
      ‖fderiv ℝ (returnMap j ∘ ((material x).symm : E n → M)) (material x x)‖ ≤
        C (stageIndex entry j) * h j ^ (2 / 5 : ℝ) := by
    have hn (y : E n) (hy : y ∈ O x) :
        ‖iteratedFDeriv ℝ 1 (native x j) y‖ ≤ C (stageIndex entry j) * h j ^ (2 / 5 : ℝ) := by
      have hrow := (hvelocity x j y hy).2 0 (Nat.zero_le _)
      rw [norm_iteratedFDerivWithin_fderivWithin (hO x).uniqueDiffOn hy,
        iteratedFDerivWithin_of_isOpen (0 + 1) (hO x) hy, pow_zero, one_mul] at hrow
      exact hrow
    have ht := Endpoint.physicalIncrement_norm_le s 1 zero_le_one (c x) (native x j)
      (returnMap j ∘ ((material x).symm : E n → M)) 1 (hO x) (hP x)
      ((hnative x j).of_le (by simp)) (hscale x) (by simpa only [mul_one] using hid x j)
      hn (hPx x)
    simpa only [iteratedFDerivWithin_of_isOpen 1 (hP x) (hPx x), norm_iteratedFDeriv_one,
      mul_one, pow_one, mul_inv_cancel₀ s.property.ne', one_mul] using ht
  have hres : Endpoint.FixedChartResidualBounds g F μ h := by
    apply Endpoint.fixedChartResidualBounds_of_outgoing_estimates g F μ h hpos hnext
    intro x
    let e := material x
    refine ⟨e, hmaterial x, hx x, ?_⟩
    intro k l
    obtain ⟨Λ, hΛ⟩ := hprices x k l
    refine ⟨Λ, ?_⟩
    filter_upwards [hΛ] with j hj
    let r := stageIndex entry j
    let m := Checks.outputGrade (blockExponent r)
    let ε := blockExponent r / 2048
    let δ := h j ^ (blockExponent r + 2 * β r)
    let uIn := h j ^ incomingExponent (stageIndex entry) β j
    let v := EuclideanSpace.single k (1 : ℝ)
    let w := EuclideanSpace.single l (1 : ℝ)
    obtain ⟨hd, hdbar, CT, R, A, hCT, hR, hA, hdisc, hcmp, herrJet, hpaid⟩ := hj
    obtain ⟨hδ, hu, hu1, hwidth, hε, hgrade⟩ :=
      operation_transfer_scales (stageIndex entry) β (stageIndex_step entry he hz)
        hβpos hβ j (hpos j) (hle j)
    have hbnd := actual_transfer_chart_contraction e (hmaterial x) g (F j) (Fbar j)
      (Werr j) (returnMap j) (hFs j) (hbar j) (herr j) (hV j)
      (h j) μ hμ.ne' (hdiff j) (D j) (pair j).2 (fun z _ ↦ hin j (e.symm z))
      (e x) v w (e.map_source (hx x)) 0 hd hdbar
      (a := δ) (u := uIn) (ε := ε) (C := CT) (R := R) (A := A) (B := C r)
      m (Nat.zero_le _) (hpos j) (hle j) hδ.le hu hu1 hwidth hε hgrade
      hCT hR hA (hC r)
      (by simpa only [pow_zero, one_mul, mul_one, norm_iteratedFDeriv_zero, Nat.sub_zero] using hdisc)
      (by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hcmp)
      (by
        intro t ht
        obtain rfl : t = 0 := Nat.le_zero.mp ht
        simp only [pow_zero, one_mul, mul_one, Nat.sub_zero]
        change ‖iteratedFDeriv ℝ 1 (Werr j ∘ (e.symm : E n → M)) (e x)‖ ≤ _
        rw [norm_iteratedFDeriv_one]
        exact herrJet)
      (by
        intro t ht
        obtain rfl : t = 0 := Nat.le_zero.mp ht
        simp only [pow_zero, one_mul]
        change ‖iteratedFDeriv ℝ 1 (returnMap j ∘ (e.symm : E n → M)) (e x)‖ ≤ _
        rw [norm_iteratedFDeriv_one]
        exact hfirst x j)
    refine ⟨CT + R + 2 * (‖v‖ * ‖w‖) * (2 : ℝ)^m * A * C r, ?_, hpaid⟩
    rw [hFstep j]
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hbnd
  exact Endpoint.scheduled_embedding_of_chart_residuals_and_budgets
    g auxiliary entry he hz state position move hstep (hFs 0) h C quota h0 h1 hnext hC
    hquota quotaAtEntry hgraded μ hμ hres project ρ derivativeCost valueCost budgets

end CriticalEmbedding.ThirdBatch09
end
