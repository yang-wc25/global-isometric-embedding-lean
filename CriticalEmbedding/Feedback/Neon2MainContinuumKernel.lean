import CriticalEmbedding.Feedback.Neon2MainManifoldNeumann
import CriticalEmbedding.Feedback.Neon2TransportSubBallKernels

/-!
# Zero-`Coefficients/` Continuum Transport Kernel & Operator Shift Bridge (`Neon2MainContinuumKernel`)

Closes the final zero-`Coefficients/` bridge feeding `manifold_guarded_neumann_solve`:

1. **Section 1 — Convexity of `compactMarkBox` & Smooth Global Extension**:
   - `convex_compactMarkBox`: proves `Convex ℝ (compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c)`.
   - `smooth_convex_extension_in_compactMarkBox`: extends any room-local path
     `q : ℝ → E n → MarkParam J n` (`x ∈ O`) via `η x • q s x + (1 - η x) • q s x₀` into a
     globally `C^∞` path staying inside `compactMarkBox` everywhere on `ℝ × E n`, agreeing
     identically with `q` where `η x = 1`, and preserving pure Stage-A spatial + `s`-derivative
     weighted jets on `univ`!

2. **Section 2 — Exact `s = 0` Ground Kernel Integral Identity**:
   - `cutSlot_zero_width_of_const_poly`: evaluates `m.cutSlot ... 0 y u v` when `m.width = 0` and
     `m.polynomial` is constant `(R, B)` via `chirped_zero_width`.
   - `globalNativeTaylorMark_zero_fullSlot_integral_eq`: combines `globalNativeTaylorMark_zero_ground`,
     `flattenPolynomialMark_chirped`, and `cutSlot_zero_width_of_const_poly` to identify the `s = 0`
     uncut integral of `(univGrowingMenu ... (grade := fun _ => 0)).fullSlot` literally with
     `«D».primaryIntegrand (z p) («D».complexColumnMark ...)`.

3. **Section 3 — `deriv`/`iteratedFDeriv` Commutation & Stage-A Continuum Transport Operator Price**:
   - `deriv_fderiv_comm` & `deriv_iteratedFDeriv_comm`: exact Schwarz commutation
     `deriv (fun r => iteratedFDeriv ℝ k (g r) x) s = iteratedFDeriv ℝ k (fun u => deriv (fun r => g r u) s) x`.
   - `exists_univGrowingMenu_continuum_transport_price`: combines `univGrowingMenu_cutSlot_and_tail_price`,
     `continuum_transport_shift_jet_split`, and `MaterialIntegralRows` for `windowDifference` (`cut - uncut`),
     producing ONE pure Stage-A constant `C_tr ≥ 0` bounding `WeightedJetBound J_ord w univ (Φ_cut - Φ_0)`
     by `C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t` for ALL basis pairs `(i, j)`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Matrix MvPolynomial Manifold IsManifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainContinuumKernel

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu
open CriticalEmbedding.Feedback.Neon2NeumannMeanRefinement
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
open CriticalEmbedding.Feedback.Neon2MainTransportMarkBox

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Convexity of `compactMarkBox` & Smooth Global Extension -/

section ConvexMarkBox

variable {n : ℕ} {J : Type*} [Fintype J]

/-- `compactMarkBox` is convex in the Euclidean space `MarkParam J n`. -/
theorem convex_compactMarkBox (J : Type*) [Fintype J] (n : ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) :
    Convex ℝ (compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c) := by
  have hCoerc : Convex ℝ
      {M : EuclideanSpace ℝ (Fin n × Fin n) | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y} := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab y
    have hLin : matToBilin n (a • M₁ + b • M₂) y y =
        a * matToBilin n M₁ y y + b * matToBilin n M₂ y y := by
      rw [map_add, map_smul, map_smul]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [hLin]
    have h1 := mul_le_mul_of_nonneg_left (hM₁ y) ha
    have h2 := mul_le_mul_of_nonneg_left (hM₂ y) hb
    calc
      c_pd * ‖y‖ ^ 2 = (a + b) * (c_pd * ‖y‖ ^ 2) := by rw [hab, one_mul]
      _ = a * (c_pd * ‖y‖ ^ 2) + b * (c_pd * ‖y‖ ^ 2) := add_mul _ _ _
      _ ≤ a * matToBilin n M₁ y y + b * matToBilin n M₂ y y := add_le_add h1 h2
  have hDamp : Convex ℝ
      (closedBall (0 : EuclideanSpace ℝ (Fin n × Fin n)) M_d ∩
        {M | ∀ y : E n, c_pd * ‖y‖ ^ 2 ≤ matToBilin n M y y}) :=
    (convex_closedBall _ _).inter hCoerc
  unfold compactMarkBox
  exact ((convex_closedBall _ _).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))).prod
    ((hDamp.prod (convex_closedBall _ _)).prod ((convex_closedBall _ _).prod (convex_closedBall _ _)))

/-- **Smooth Convex Global Extension inside `compactMarkBox`**:
Given a room-local smooth path `q : ℝ → E n → MarkParam J n` on `univ ×ˢ O` and a bump
`η : E n → ℝ` supported inside open `O` with `0 ≤ η ≤ 1` and `x₀ ∈ O`, defines the globally `C^∞`
convex blend `q_glob s x := if x ∈ O then η x • q s x + (1 - η x) • q s x₀ else q s x₀`, staying
inside `compactMarkBox` everywhere on `[0, 1] × E n` and preserving weighted spatial + `s`-jets! -/
theorem smooth_convex_extension_in_compactMarkBox
    {O : Set (E n)} (hOpenO : IsOpen O) {x₀ : E n} (hx₀ : x₀ ∈ O)
    {q : ℝ → E n → MarkParam J n}
    (hqSm : ContDiffOn ℝ ∞ (fun p : ℝ × E n => q p.1 p.2) (univ ×ˢ O))
    {η : E n → ℝ} (hηSm : ContDiff ℝ ∞ η)
    (hη0 : ∀ x, 0 ≤ η x) (hη1 : ∀ x, η x ≤ 1)
    (hηSupp : tsupport η ⊆ O)
    {M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ}
    (hqBox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, q s x ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c)
    {J_ord : ℕ} {w : Pos} {B_η L_q θ_tr : ℝ}
    (hBη : 0 ≤ B_η) (hLq : 0 ≤ L_q) (hθ : 0 ≤ θ_tr)
    (hηJet : WeightedJetBound (J_ord + 1) w univ η B_η)
    (hqSpace : ∀ s ∈ Icc (0 : ℝ) 1, WeightedJetBound (J_ord + 1) w O (q s) L_q)
    (hqDeriv : ∀ s ∈ Icc (0 : ℝ) 1, WeightedJetBound J_ord w O (fun x => deriv (fun r => q r x) s) (L_q * θ_tr)) :
    let q_glob : ℝ → E n → MarkParam J n :=
      fun s x => if x ∈ O then η x • q s x + (1 - η x) • q s x₀ else q s x₀
    ContDiff ℝ ∞ (fun p : ℝ × E n => q_glob p.1 p.2) ∧
    (∀ s x, η x = 1 → q_glob s x = q s x) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : E n, q_glob s x ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      WeightedJetBound (J_ord + 1) w univ (q_glob s) ((2 : ℝ) ^ (J_ord + 1) * (2 * B_η + 1) * L_q)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      WeightedJetBound J_ord w univ (fun x => deriv (fun r => q_glob r x) s)
        ((2 : ℝ) ^ J_ord * (2 * B_η + 1) * (L_q * θ_tr))) := by
  intro q_glob
  have hq0Sm : ContDiff ℝ ∞ (fun s : ℝ => q s x₀) := by
    have hComp : ContDiffOn ℝ ∞ ((fun p : ℝ × E n => q p.1 p.2) ∘ (fun s : ℝ => (s, x₀))) univ :=
      hqSm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s _ => ⟨mem_univ s, hx₀⟩
    exact contDiffOn_univ.mp hComp
  have hGlobOnO (p : ℝ × E n) (hp : p.2 ∈ O) :
      (fun u : ℝ × E n => q_glob u.1 u.2) =ᶠ[𝓝 p]
        (fun u : ℝ × E n => η u.2 • q u.1 u.2 + (1 - η u.2) • q u.1 x₀) := by
    filter_upwards [(isOpen_univ.prod hOpenO).mem_nhds ⟨mem_univ p.1, hp⟩] with u hu
    dsimp only [q_glob]; simp only [hu.2, ↓reduceIte]
  have hGlobOff (p : ℝ × E n) (hp : p.2 ∉ tsupport η) :
      (fun u : ℝ × E n => q_glob u.1 u.2) =ᶠ[𝓝 p] (fun u : ℝ × E n => q u.1 x₀) := by
    have hOpenC : IsOpen ((tsupport η)ᶜ) := (isClosed_tsupport η).isOpen_compl
    filter_upwards [(isOpen_univ.prod hOpenC).mem_nhds ⟨mem_univ p.1, hp⟩] with u hu
    have hZero : η u.2 = 0 := image_eq_zero_of_notMem_tsupport hu.2
    dsimp only [q_glob]
    split_ifs <;> simp [hZero]
  have hSmooth : ContDiff ℝ ∞ (fun p : ℝ × E n => q_glob p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 ∈ O
    · have hOn : ContDiffOn ℝ ∞ (fun u : ℝ × E n => η u.2 • q u.1 u.2 + (1 - η u.2) • q u.1 x₀)
          (univ ×ˢ O) :=
        ((hηSm.comp contDiff_snd).contDiffOn.smul hqSm).add
          (((contDiff_const.sub (hηSm.comp contDiff_snd)).contDiffOn).smul
            (hq0Sm.comp contDiff_fst).contDiffOn)
      exact (hOn.contDiffAt ((isOpen_univ.prod hOpenO).mem_nhds ⟨mem_univ p.1, hp⟩)).congr_of_eventuallyEq
        (hGlobOnO p hp)
    · have hpOff : p.2 ∉ tsupport η := fun h => hp (hηSupp h)
      exact ((hq0Sm.comp contDiff_fst).contDiffAt).congr_of_eventuallyEq (hGlobOff p hpOff)
  have hEqOne (s : ℝ) (x : E n) (h1 : η x = 1) : q_glob s x = q s x := by
    have hxSupp : x ∈ tsupport η := subset_tsupport η (by simp [Function.mem_support, h1])
    dsimp only [q_glob]
    simp only [hηSupp hxSupp, ↓reduceIte, h1, one_smul, sub_self, zero_smul, add_zero]
  have hBox (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : E n) :
      q_glob s x ∈ compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c := by
    dsimp only [q_glob]
    split_ifs with hxO
    · exact convex_compactMarkBox J n M_w M_wt M_ξ M_d c_pd M_ch M_c
        (hqBox s hs x hxO) (hqBox s hs x₀ hx₀) (hη0 x) (sub_nonneg.mpr (hη1 x)) (by ring)
    · exact hqBox s hs x₀ hx₀
  have hBlendJet : ∀ {K_ord : ℕ} {M : ℝ} (_hM : 0 ≤ M)
      {f_O : E n → MarkParam J n} {f_glob : E n → MarkParam J n},
      (∀ x ∈ O, f_glob =ᶠ[𝓝 x] fun u => η u • f_O u + (1 - η u) • f_O x₀) →
      (∀ x, x ∉ tsupport η → f_glob =ᶠ[𝓝 x] fun _ => f_O x₀) →
      ContDiffOn ℝ ∞ f_O O →
      WeightedJetBound K_ord w O f_O M →
      WeightedJetBound K_ord w univ η B_η →
      WeightedJetBound K_ord w univ f_glob ((2 : ℝ) ^ K_ord * (2 * B_η + 1) * M) := by
    intro K_ord M hM f_O f_glob hOnEq hOffEq hfSm hfJet hηK
    have hConstJet : JetBudget K_ord w O O (fun _ : E n => f_O x₀) M := by
      refine ⟨contDiffOn_const, hM, fun k hk x _ => ?_⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hfJet.2 0 (Nat.zero_le _) x₀ hx₀
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]; exact hM
    have hOneSubJet : JetBudget K_ord w O O (fun u : E n => (1 : ℝ) - η u) (1 + B_η) := by
      have h1 : JetBudget K_ord w O O (fun _ : E n => (1 : ℝ)) 1 := by
        refine ⟨contDiffOn_const, zero_le_one, fun k hk x _ => ?_⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]; exact zero_le_one
      have hηO : JetBudget K_ord w O O (fun u : E n => -η u) B_η := by
        have hNeg := JetBudget.const_smul hOpenO Subset.rfl (-1 : ℝ)
          (⟨hηSm.contDiffOn.of_le (by simp), hηK.1, fun k hk x _ => hηK.2 k hk x (mem_univ x)⟩ :
            JetBudget K_ord w O O η B_η)
        have hEq : (-1 : ℝ) • η = fun u => -η u := funext fun u => by simp
        rw [← hEq]
        simpa only [abs_neg, abs_one, one_mul] using hNeg
      have hEq2 : (fun _ : E n => (1 : ℝ)) + (fun u : E n => -η u) = fun u => (1 : ℝ) - η u :=
        funext fun u => by simp [sub_eq_add_neg]
      rw [← hEq2]
      exact JetBudget.add hOpenO Subset.rfl h1 hηO
    have hTerm1 := JetBudget.smul hOpenO Subset.rfl
      (⟨hηSm.contDiffOn.of_le (by simp), hηK.1, fun k hk x _ => hηK.2 k hk x (mem_univ x)⟩ :
        JetBudget K_ord w O O η B_η)
      ⟨hfSm.of_le (by simp), hfJet⟩
    have hTerm2 := JetBudget.smul hOpenO Subset.rfl hOneSubJet hConstJet
    have hSumO := JetBudget.add hOpenO Subset.rfl hTerm1 hTerm2
    refine ⟨by positivity, fun k hk x _ => ?_⟩
    by_cases hxO : x ∈ O
    · have hEqD := ((hOnEq x hxO).iteratedFDeriv ℝ k).self_of_nhds
      rw [hEqD]
      exact (hSumO.2.2 k hk x hxO).trans_eq (by ring)
    · have hxOff : x ∉ tsupport η := fun h => hxO (hηSupp h)
      have hEqD := ((hOffEq x hxOff).iteratedFDeriv ℝ k).self_of_nhds
      rw [hEqD]
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 : ‖f_O x₀‖ ≤ M := by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hfJet.2 0 (Nat.zero_le _) x₀ hx₀
        have hGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ K_ord * (2 * B_η + 1) := by
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K_ord := one_le_pow₀ (by norm_num)
          nlinarith only [h2, hBη]
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          h0.trans (le_mul_of_one_le_left hM hGe1)
      · rw [iteratedFDeriv_const_of_ne hk0, Pi.zero_apply, norm_zero, mul_zero]; positivity
  refine ⟨hSmooth, hEqOne, hBox, ?_, ?_⟩
  · intro s hs
    have hqSlice : ContDiffOn ℝ ∞ (q s) O :=
      hqSm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ s, hx⟩
    exact hBlendJet hLq
      (fun x hx => by
        filter_upwards [hOpenO.mem_nhds hx] with u hu
        dsimp only [q_glob]; simp only [hu, ↓reduceIte])
      (fun x hx => by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with u hu
        have hZ : η u = 0 := image_eq_zero_of_notMem_tsupport hu
        dsimp only [q_glob]; split_ifs <;> simp [hZ])
      hqSlice (hqSpace s hs) hηJet
  · intro s hs
    have hDerivSm : ContDiffOn ℝ ∞ (fun x => deriv (fun r => q r x) s) O := by
      have hInl : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun p : ℝ × E n => q p.1 p.2) (s, x) (1, (0 : E n))) O := by
        intro x hx
        have hAt : ContDiffAt ℝ ∞ (fun p : ℝ × E n => q p.1 p.2) (s, x) :=
          hqSm.contDiffAt ((isOpen_univ.prod hOpenO).mem_nhds ⟨mem_univ s, hx⟩)
        exact (((hAt.fderiv_right (m := ∞) (by simp)).comp x
          (contDiff_const.prodMk contDiff_id).contDiffAt).clm_apply contDiffAt_const).contDiffWithinAt
      refine hInl.congr fun x hx => ?_
      have hAt : DifferentiableAt ℝ (fun p : ℝ × E n => q p.1 p.2) (s, x) :=
        (hqSm.contDiffAt ((isOpen_univ.prod hOpenO).mem_nhds ⟨mem_univ s, hx⟩)).differentiableAt (by simp)
      have hLine : HasDerivAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : E n)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      exact (hAt.hasFDerivAt.comp_hasDerivAt s hLine).deriv
    have hηJ : WeightedJetBound J_ord w univ η B_η :=
      ⟨hηJet.1, fun k hk x hx => hηJet.2 k (by omega) x hx⟩
    exact hBlendJet (mul_nonneg hLq hθ)
      (fun x hx => by
        filter_upwards [hOpenO.mem_nhds hx] with u hu
        have hEqR : (fun r => q_glob r u) = fun r => η u • q r u + (1 - η u) • q r x₀ := by
          funext r; dsimp only [q_glob]; simp only [hu, ↓reduceIte]
        rw [hEqR]
        have hd1 : DifferentiableAt ℝ (fun r => q r u) s :=
          ((hqSm.contDiffAt ((isOpen_univ.prod hOpenO).mem_nhds ⟨mem_univ s, hu⟩)).comp s
            (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
        have hd0 : DifferentiableAt ℝ (fun r => q r x₀) s :=
          hq0Sm.contDiffAt.differentiableAt (by simp)
        exact ((hd1.hasDerivAt.const_smul (η u)).add (hd0.hasDerivAt.const_smul (1 - η u))).deriv)
      (fun x hx => by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with u hu
        have hZ : η u = 0 := image_eq_zero_of_notMem_tsupport hu
        have hEqR : (fun r => q_glob r u) = fun r => q r x₀ := by
          funext r; dsimp only [q_glob]; split_ifs <;> simp [hZ]
        rw [hEqR])
      hDerivSm (hqDeriv s hs) hηJ

end ConvexMarkBox

/-! ## Section 2: Exact `s = 0` Ground Kernel Integral Identity -/

section ZeroWidthGroundIntegral

variable {n k : ℕ} {M τ : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [Fintype τ]

/-- Exact zero-width uncut slot formula when `m.width = 0` and `m.polynomial` is constant `(R, B)`. -/
theorem cutSlot_zero_width_of_const_poly {J : Type*} [Fintype J]
    (m : PolynomialMark J n (criticalDim n)) (χ : E n → ℝ)
    (coord : Fin n → E n →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (hχ0 : χ 0 = 1) (hW0 : m.width = 0) (R B : E (criticalDim n))
    (hRe : ∀ y, m.polynomial coord grade multi m.realCoeff y = R)
    (hIm : ∀ y, m.polynomial coord grade multi m.imagCoeff y = B)
    (y u v : E n) :
    m.cutSlot χ coord grade multi 0 y u v =
      m.weight * ((1 / 2 : ℝ) * Real.exp (-(m.damping y y)) * (‖R‖ ^ 2 + ‖B‖ ^ 2) *
        m.frequency u * m.frequency v) := by
  have hAmp (j : Bool) : m.chartAmplitude χ coord grade multi true j 0 =
      fun t => chirpedPiece j m.damping m.chirp R B t := by
    funext t
    have hRel : relativeFactor (fun w => m.damping w w) t = Real.exp ((‖t‖ ^ 2 - m.damping t t) / 2) := by
      unfold relativeFactor; congr 1; ring
    unfold PolynomialMark.chartAmplitude PolynomialMark.chirped chirpedPiece
    simp only [↓reduceIte, zero_smul, hχ0, one_smul, hRe, hIm, hRel]
  unfold PolynomialMark.cutSlot
  rw [hAmp false, hAmp true, hW0]
  exact congrArg (fun w : ℝ => m.weight * w)
    (chirped_zero_width m.frequency m.damping m.chirp (fun _ => R) (fun _ => B) y u v)

/-- **Exact `s = 0` Continuum Integral Identity for Grade-Flattened `globalNativeTaylorMark`**:
At `s = 0`, the uncut integral of `(univGrowingMenu ... (grade := fun _ => 0)).fullSlot` at
`polynomialMarkToParam (flattenPolynomialMark ... M₀)` equals `«D».primaryIntegrand` literally! -/
theorem globalNativeTaylorMark_zero_fullSlot_integral_eq {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    (basis : Module.Basis τ ℝ S) («D» : NormalMeanChart S k F e μ)
    {K Ω : Set Z} (T : NativeMaterialBuffer K Ω)
    (H : Z → Matrix (Fin n) (Fin n) ℂ) (ξ : Z → StrongDual ℝ (E n))
    (fs : List (Z → Fin n → MvPolynomial (Fin n) ℂ)) (hNonempty : 0 < fs.length)
    (z : Z → E n) (buf weight : Z → ℝ) (q dDeg : ℕ)
    (p : Z) (hp : p ∈ T.body) (hz : z p ∈ «D».domain)
    (hG : ContDiffAt ℝ ∞ (F ∘ (e.symm : E n → M)) (z p))
    (b : Fin 2 → StrongDual ℝ (E n))
    (hb : ∀ j, mixedStressPencil «D».stress («D».row (z p)) (ξ p) (b j) = 0)
    (hLast : fs.get ⟨fs.length - 1, Nat.sub_lt hNonempty zero_lt_one⟩ p =
      fun i => C (nativeRightColumn b i))
    (χ : E n → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (u v : E n) :
    let «G» := F ∘ (e.symm : E n → M)
    let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
    let Uidx := Fin fs.length × Fin 3
    let cap := n * (dDeg + 1)
    let rows := fun (idx : Uidx) a =>
      markedReceiverRow basis «D».stress μ «G» «D».frame idStr H ξ (fs.get idx.1) dDeg a idx.2
    let grade := fun idx : Uidx => positiveGrade fs idx.1
    let shift := fun idx : Uidx => idx.2.val
    let M₀ := globalNativeTaylorMark q cap T rows z grade buf weight ξ H (0, p)
    let m₀ := polynomialMarkToParam (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀)
    let U := univGrowingMenu (Fin (Fintype.card (NativeFrozenSlot Uidx n cap q))) n
      χ compactχ smoothχ frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap q)
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let mass : ℝ := nativeGaussianMass (materialHessianPart H Complex.imCLM p) * weight p
    (∫ y : E n, U.fullSlot u v (m₀, y)) =
      «D».primaryIntegrand (z p) («D».complexColumnMark (z p) (ξ p) (b 0) (b 1) mass)
        («D».stress.symm (symmetricSquareProduct (E n) u v)) := by
  intro «G» idStr Uidx cap rows grade shift M₀ m₀ U mass
  have hAt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Z → B) : T.extend f p = f p :=
    (T.extend_germ f hp).self_of_nhds
  have hGround := globalNativeTaylorMark_zero_ground basis «D» T H ξ fs hNonempty z buf weight q dDeg
    p hp hz hG b hb hLast
  have hWidth0 : (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).width = 0 := by
    change (0 : ℝ) * T.extend buf p = 0; rw [zero_mul]
  have hPt (y : E n) :
      U.fullSlot u v (m₀, y) =
        (weight p * ((1 / 2 : ℝ) * (‖«D».groundVector (z p) (ξ p) (b 0)‖ ^ 2 +
            ‖«D».groundVector (z p) (ξ p) (b 1)‖ ^ 2) * (ξ p u * ξ p v))) *
          Real.exp (-(materialHessianPart H Complex.imCLM p y y)) := by
    change (markParamToPolynomialMark m₀).cutSlot χ frozenCoordinate (fun _ => 0)
        (nativeSlotPowers (J := Uidx) cap q) 0 y u v = _
    rw [markParamToPolynomialMark_polynomialMarkToParam]
    have hRe (y' : E n) :
        (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).polynomial
          frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap q)
          (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).realCoeff y' =
        -«D».groundVector (z p) (ξ p) (b 1) :=
      (flattenPolynomialMark_polynomial (nativeSlotGrade (n := n) cap q shift) M₀
        frozenCoordinate (nativeSlotPowers (J := Uidx) cap q) M₀.realCoeff y').trans (hGround y').1
    have hIm (y' : E n) :
        (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).polynomial
          frozenCoordinate (fun _ => 0) (nativeSlotPowers (J := Uidx) cap q)
          (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).imagCoeff y' =
        «D».groundVector (z p) (ξ p) (b 0) :=
      (flattenPolynomialMark_polynomial (nativeSlotGrade (n := n) cap q shift) M₀
        frozenCoordinate (nativeSlotPowers (J := Uidx) cap q) M₀.imagCoeff y').trans (hGround y').2
    rw [cutSlot_zero_width_of_const_poly _ χ frozenCoordinate (fun _ => 0)
      (nativeSlotPowers (J := Uidx) cap q) hχ0 hWidth0 _ _ hRe hIm y u v]
    have hWt : (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).weight = weight p :=
      hAt weight
    have hFr : (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).frequency = ξ p :=
      hAt ξ
    have hDp : (flattenPolynomialMark (nativeSlotGrade (n := n) cap q shift) M₀).damping =
        materialHessianPart H Complex.imCLM p := hAt _
    rw [hWt, hFr, hDp, norm_neg]
    ring
  simp_rw [hPt]
  rw [integral_const_mul, «D».complexColumnMark_slot]
  change (weight p * ((1 / 2 : ℝ) * (‖«D».groundVector (z p) (ξ p) (b 0)‖ ^ 2 +
      ‖«D».groundVector (z p) (ξ p) (b 1)‖ ^ 2) * (ξ p u * ξ p v))) *
    nativeGaussianMass (materialHessianPart H Complex.imCLM p) = _
  dsimp only [mass, NormalMeanChart.groundEnergy]
  ring

end ZeroWidthGroundIntegral

/-! ## Section 3: Schwarz Commutation & Pure Stage-A Continuum Transport Operator Price -/

section ContinuumTransportOperator

variable {n : ℕ}

local notation "X" => E n

/-- Schwarz symmetry identity relating `(D²H)(s, x)(e_r 1) ∘ e_x` and `fderiv ℝ (fun u => deriv (fun r => g r u) s) x`. -/
private theorem fderiv_deriv_eq_compL {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → X → G) (hg : ContDiff ℝ ∞ (fun p : ℝ × X => g p.1 p.2)) (s : ℝ) (x : X) :
    (fderiv ℝ (fderiv ℝ (fun p : ℝ × X => g p.1 p.2)) (s, x) (ContinuousLinearMap.inl ℝ ℝ X 1)).comp
        (ContinuousLinearMap.inr ℝ ℝ X) =
      fderiv ℝ (fun u => deriv (fun r => g r u) s) x := by
  let H : ℝ × X → G := fun p => g p.1 p.2
  let e_r : ℝ →L[ℝ] ℝ × X := ContinuousLinearMap.inl ℝ ℝ X
  let e_x : X →L[ℝ] ℝ × X := ContinuousLinearMap.inr ℝ ℝ X
  have hDr (u : X) : deriv (fun r => g r u) s = fderiv ℝ H (s, u) (e_r 1) := by
    have h1 : HasDerivAt (fun r : ℝ => (r, u)) (e_r 1) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
    exact ((hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1).deriv
  have hF2 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) (s, x)) (s, x) :=
    ((hg.fderiv_right (m := ∞) (by simp)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  let L_ev : (ℝ × X →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (e_r 1)
  have hRhsEq : (fun u => deriv (fun r => g r u) s) = fun u => L_ev (fderiv ℝ H (s, u)) :=
    funext fun u => hDr u
  have hLineX : HasFDerivAt (fun u : X => (s, u)) e_x x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have hRhs : fderiv ℝ (fun u => deriv (fun r => g r u) s) x =
      (L_ev.comp (fderiv ℝ (fderiv ℝ H) (s, x))).comp e_x := by
    rw [hRhsEq]
    exact (L_ev.hasFDerivAt.comp (s, x) hF2 |>.comp x hLineX).fderiv
  rw [hRhs]
  ext v
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (e_r 1) (e_x v)

/-- Schwarz commutation of `deriv` in `r : ℝ` and `iteratedFDeriv ℝ k` in `x : X` for smooth `g : ℝ → X → G`. -/
theorem deriv_iteratedFDeriv_comm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → X → G) (hg : ContDiff ℝ ∞ (fun p : ℝ × X => g p.1 p.2)) (k : ℕ) (s : ℝ) (x : X) :
    deriv (fun r => iteratedFDeriv ℝ k (g r) x) s =
      iteratedFDeriv ℝ k (fun u => deriv (fun r => g r u) s) x := by
  induction k generalizing x with
  | zero =>
    let L0 : G →L[ℝ] (X [×0]→L[ℝ] G) :=
      (continuousMultilinearCurryFin0 ℝ X G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hEq (r : ℝ) : iteratedFDeriv ℝ 0 (g r) x = L0 (g r x) := ContinuousMultilinearMap.ext fun _ => rfl
    have hDr : HasDerivAt (fun r => g r x) (deriv (fun r => g r x) s) s :=
      ((hg.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp)).hasDerivAt
    rw [funext hEq]
    exact (L0.hasFDerivAt.comp_hasDerivAt s hDr).deriv
  | succ k ih =>
    let H : ℝ × X → G := fun p => g p.1 p.2
    let Lj : ((ℝ × X) [×k]→L[ℝ] G) →L[ℝ] (X [×k]→L[ℝ] G) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inr ℝ ℝ X)
    let h : ℝ → X → (X [×k]→L[ℝ] G) := fun r u => iteratedFDeriv ℝ k (g r) u
    have hhEq (p : ℝ × X) : h p.1 p.2 = Lj (iteratedFDeriv ℝ k H p) := by
      have hSlice := material_affine_slice_jet H hg (p.1, (0 : X)) (ContinuousLinearMap.inr ℝ ℝ X) p.2 k
      have hArg : (fun u : X => H ((p.1, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X u)) = g p.1 := by
        funext u; simp [H]
      have hPt : (p.1, (0 : X)) + ContinuousLinearMap.inr ℝ ℝ X p.2 = p := by simp
      rw [hArg, hPt] at hSlice
      exact hSlice
    have hhSm : ContDiff ℝ ∞ (fun p : ℝ × X => h p.1 p.2) := by
      have hFun : (fun p : ℝ × X => h p.1 p.2) = fun p => Lj (iteratedFDeriv ℝ k H p) := funext hhEq
      rw [hFun]
      exact Lj.contDiff.comp (hg.iteratedFDeriv_right (m := ∞) (i := k) (by simp))
    let e_cur := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) G).symm
    let L_cur : (X →L[ℝ] (X [×k]→L[ℝ] G)) →L[ℝ] (X [×(k + 1)]→L[ℝ] G) :=
      e_cur.toContinuousLinearEquiv.toContinuousLinearMap
    have hSucc (f : X → G) (u : X) :
        iteratedFDeriv ℝ (k + 1) f u = L_cur (fderiv ℝ (iteratedFDeriv ℝ k f) u) := by
      rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    have hEqR : (fun r => iteratedFDeriv ℝ (k + 1) (g r) x) = fun r => L_cur (fderiv ℝ (h r) x) :=
      funext fun r => hSucc (g r) x
    let L_both :=
      LinearMap.mkContinuous
        ({ toFun := fun (T : ℝ × X →L[ℝ] (X [×k]→L[ℝ] G)) =>
            e_cur (T.comp (ContinuousLinearMap.inr ℝ ℝ X))
           map_add' := fun T₁ T₂ => by
            rw [ContinuousLinearMap.add_comp, map_add]
           map_smul' := fun c T => by
            rw [ContinuousLinearMap.smul_comp, map_smul]; rfl } :
          (ℝ × X →L[ℝ] (X [×k]→L[ℝ] G)) →ₗ[ℝ] (X [×(k + 1)]→L[ℝ] G))
        1 fun T => by
          have hInr : ‖ContinuousLinearMap.inr ℝ ℝ X‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
          change ‖e_cur (T.comp (ContinuousLinearMap.inr ℝ ℝ X))‖ ≤ 1 * ‖T‖
          rw [one_mul, e_cur.norm_map]
          exact (ContinuousLinearMap.opNorm_comp_le T _).trans
            ((mul_le_mul_of_nonneg_left hInr (norm_nonneg T)).trans_eq (mul_one _))
    have hFdEq (r : ℝ) :
        fderiv ℝ (h r) x = (fderiv ℝ (fun p : ℝ × X => h p.1 p.2) (r, x)).comp (ContinuousLinearMap.inr ℝ ℝ X) := by
      have h1 : HasFDerivAt (fun v : X => (r, v)) (ContinuousLinearMap.inr ℝ ℝ X) x :=
        (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
      exact ((hhSm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x h1).fderiv
    have hF2h : HasFDerivAt (fderiv ℝ (fun p : ℝ × X => h p.1 p.2))
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × X => h p.1 p.2)) (s, x)) (s, x) :=
      ((hhSm.fderiv_right (m := ∞) (by simp)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hLineR : HasDerivAt (fun r : ℝ => (r, x)) (ContinuousLinearMap.inl ℝ ℝ X 1) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hDerCur : deriv (fun r => L_cur (fderiv ℝ (h r) x)) s =
        L_cur ((fderiv ℝ (fderiv ℝ (fun p : ℝ × X => h p.1 p.2)) (s, x)
          (ContinuousLinearMap.inl ℝ ℝ X 1)).comp (ContinuousLinearMap.inr ℝ ℝ X)) := by
      have hFun : (fun r => L_cur (fderiv ℝ (h r) x)) =
          fun r => L_both (fderiv ℝ (fun p : ℝ × X => h p.1 p.2) (r, x)) :=
        funext fun r => congrArg L_cur (hFdEq r)
      rw [hFun]
      exact ((L_both.hasFDerivAt.comp (s, x) hF2h).comp_hasDerivAt s hLineR).deriv
    rw [hEqR, hDerCur, fderiv_deriv_eq_compL h hhSm s x, hSucc]
    congr 2
    funext u
    exact ih u

/-- Helper: pull `iteratedFDeriv` bound through a smooth path `q s : X → MarkParam J n`. -/
private theorem pull_weightedJet_along_path {J : Type*} [Fintype J]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P_set : Set (MarkParam J n)} {J_ord N_ord : ℕ} (hN : N_ord ≤ J_ord + 1)
    {w : Pos} {L_q : ℝ} (hLq1 : 1 ≤ L_q)
    {q : ℝ → X → MarkParam J n} (hqSm : ContDiff ℝ ∞ (fun p : ℝ × X => q p.1 p.2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hqBox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X, q s x ∈ P_set)
    (hqSpace : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 1 ≤ k → k ≤ J_ord + 1 → ∀ x : X,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (q s) x‖ ≤ L_q)
    {F_m : MarkParam J n → G} (hFsm : ContDiff ℝ ∞ F_m)
    {A : ℝ} (hA : 0 ≤ A) (hFBd : ∀ m ∈ P_set, ∀ l ≤ N_ord, ‖iteratedFDeriv ℝ l F_m m‖ ≤ A) :
    WeightedJetBound N_ord w univ (fun x => F_m (q s x)) ((N_ord.factorial : ℝ) * A * L_q ^ N_ord) := by
  have hLq0 : 0 ≤ L_q := zero_le_one.trans hLq1
  have hqS : ContDiff ℝ ∞ (q s) := hqSm.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨by positivity, fun k hk x _ => ?_⟩
  have hOuter (l : ℕ) (hl : l ≤ k) : ‖iteratedFDeriv ℝ l F_m (q s x)‖ ≤ A :=
    hFBd (q s x) (hqBox s hs x) l (hl.trans hk)
  have hInner (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k) :
      ‖iteratedFDeriv ℝ l (q s) x‖ ≤ (L_q / (w : ℝ)) ^ l := by
    rw [div_pow, le_div_iff₀ (pow_pos w.property l), mul_comm]
    exact (hqSpace s hs l hl1 (hlk.trans (hk.trans hN)) x).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hLq1 hl1)
  have hCh := norm_iteratedFDerivWithin_comp_le hFsm.contDiffOn hqS.contDiffOn (n := k) (by simp)
    isOpen_univ.uniqueDiffOn isOpen_univ.uniqueDiffOn (mapsTo_univ _ _) (mem_univ x)
    (fun l hl => by rw [iteratedFDerivWithin_univ]; exact hOuter l hl)
    (fun l hl1 hlk => by rw [iteratedFDerivWithin_univ]; exact hInner l hl1 hlk)
  rw [iteratedFDerivWithin_univ] at hCh
  calc
    (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (F_m ∘ q s) x‖
        ≤ (w : ℝ) ^ k * ((k.factorial : ℝ) * A * (L_q / (w : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left hCh (pow_nonneg w.property.le k)
    _ = (k.factorial : ℝ) * A * L_q ^ k := by rw [div_pow]; field_simp [w.property.ne']
    _ ≤ (N_ord.factorial : ℝ) * A * L_q ^ N_ord :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
            (pow_le_pow_right₀ hLq1 hk) (pow_nonneg hLq0 k) (mul_nonneg (Nat.cast_nonneg _) hA)

/-- Helper: combine the uncut shift integral `Φ_uncut - Φ_0` and the tail integral `∫ y, g_tail y x`
via `MaterialIntegralRows`, splitting `iteratedFDeriv ℝ k (Φ_cut - Φ_0) x` additively. -/
private theorem continuum_transport_uncut_add_jet
    {J_ord : ℕ} {c_pd M_F B_t : ℝ} (hcHalf : 0 < c_pd / 2) (hMF0 : 0 ≤ M_F) (hBt : 0 ≤ B_t)
    {w d : Pos}
    (H_unc : ℝ → X → X → ℝ) (hHuncSm : ContDiff ℝ ∞ (fun p : (ℝ × X) × X => H_unc p.1.1 p.1.2 p.2))
    (t : X → ℝ) (htSm : ContDiff ℝ ∞ t)
    (htJet : WeightedJetBound (J_ord + 1) w univ t B_t)
    (hH1Bd : ∀ (y : X) (k : ℕ), k ≤ J_ord + 1 → ∀ x : X,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H_unc 1 u y) x‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))
    (hH0Bd : ∀ (y : X) (k : ℕ), k ≤ J_ord → ∀ x : X,
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H_unc 0 u y) x‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2))
    (g_tail : X → X → ℝ) (hgtSm : ∀ y : X, ContDiff ℝ ∞ (g_tail y))
    (hgtCont : ∀ (k : ℕ) (u : X), Continuous (fun y : X => iteratedFDeriv ℝ k (g_tail y) u))
    (rowsT : MaterialIntegralRows J_ord w univ volume g_tail)
    (Φ_cut : X → ℝ)
    (hSplitEq :
      (fun x : X => Φ_cut x - t x * ∫ y : X, H_unc 0 x y) =
        (fun x : X => ((d : ℝ) ^ n)⁻¹ * (∫ z : X, t z * H_unc 1 z (siteOffset d x z)) -
          t x * ∫ y : X, H_unc 0 x y) +
        (fun x : X => ∫ y : X, g_tail y x))
    {k : ℕ} (hk : k ≤ J_ord) (x : X) :
    iteratedFDeriv ℝ k (fun u => Φ_cut u - t u * ∫ y : X, H_unc 0 u y) x =
      iteratedFDeriv ℝ k (fun u => ((d : ℝ) ^ n)⁻¹ * (∫ z : X, t z * H_unc 1 z (siteOffset d u z)) -
        t u * ∫ y : X, H_unc 0 u y) x +
      iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x := by
  let Φ_uncut : X → ℝ := fun u => ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z * H_unc 1 z (siteOffset d u z)
  let Φ_0 : X → ℝ := fun u => t u * ∫ y : X, H_unc 0 u y
  let gU : X → X → ℝ := fun y u =>
    t (u - (d : ℝ) • y) * H_unc 1 (u - (d : ℝ) • y) y - t u * H_unc 0 u y
  have hgUSm (y : X) : ContDiff ℝ ∞ (gU y) :=
    ((htSm.comp (contDiff_id.sub contDiff_const)).mul
      ((hHuncSm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).comp
        (contDiff_id.sub contDiff_const))).sub
      (htSm.mul (hHuncSm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)))
  have hgUCont (l : ℕ) (u : X) : Continuous (fun y : X => iteratedFDeriv ℝ l (gU y) u) := by
    let F_u : X × X → ℝ := fun p =>
      t (p.1 - (d : ℝ) • p.2) * H_unc 1 (p.1 - (d : ℝ) • p.2) p.2 - t p.1 * H_unc 0 p.1 p.2
    have hSh : ContDiff ℝ ∞ (fun p : X × X => p.1 - (d : ℝ) • p.2) :=
      contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ))
    have hFu : ContDiff ℝ ∞ F_u :=
      ((htSm.comp hSh).mul (hHuncSm.comp ((contDiff_const.prodMk hSh).prodMk contDiff_snd))).sub
        ((htSm.comp contDiff_fst).mul (hHuncSm.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)))
    let Lj : ((X × X) [×l]→L[ℝ] ℝ) →L[ℝ] (X [×l]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin l => ContinuousLinearMap.inl ℝ X X)
    have hEq (y : X) : iteratedFDeriv ℝ l (gU y) u = Lj (iteratedFDeriv ℝ l F_u (u, y)) := by
      have hSl := material_affine_slice_jet F_u hFu ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) u l
      have hArg : (fun v : X => F_u (((0 : X), y) + ContinuousLinearMap.inl ℝ X X v)) = gU y := by
        funext v; simp [F_u, gU]
      have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X u = (u, y) := by simp
      rw [hArg, hPt] at hSl; exact hSl
    rw [funext hEq]
    exact Lj.continuous.comp ((hFu.iteratedFDeriv_right (m := ∞) (i := l) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))
  let envU : X → ℝ := fun y => 2 * ((2 : ℝ) ^ J_ord * B_t * M_F) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)
  have hgUBd (y : X) (l : ℕ) (hl : l ≤ J_ord) (u : X) :
      (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (gU y) u‖ ≤ envU y := by
    have hS1 := (JetBudget.smul isOpen_univ Subset.rfl
      (⟨htSm.contDiffOn.of_le (by simp), ⟨htJet.1, fun m hm z _ => htJet.2 m (by omega) z (mem_univ z)⟩⟩ :
        JetBudget J_ord w univ univ t B_t)
      (⟨(hHuncSm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).contDiffOn.of_le (by simp),
        ⟨by positivity, fun m hm z _ => hH1Bd y m (by omega) z⟩⟩ :
        JetBudget J_ord w univ univ (fun v => H_unc 1 v y) (M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))).2
    have hS0 := (JetBudget.smul isOpen_univ Subset.rfl
      (⟨htSm.contDiffOn.of_le (by simp), ⟨htJet.1, fun m hm z _ => htJet.2 m (by omega) z (mem_univ z)⟩⟩ :
        JetBudget J_ord w univ univ t B_t)
      (⟨(hHuncSm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).contDiffOn.of_le (by simp),
        ⟨by positivity, fun m hm z _ => hH0Bd y m hm z⟩⟩ :
        JetBudget J_ord w univ univ (fun v => H_unc 0 v y) (M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)))).2
    have hSubD : iteratedFDeriv ℝ l (gU y) u =
        iteratedFDeriv ℝ l (fun v => t v * H_unc 1 v y) (u - (d : ℝ) • y) -
          iteratedFDeriv ℝ l (fun v => t v * H_unc 0 v y) u := by
      have hf1 : ContDiff ℝ ∞ (fun v : X => t v * H_unc 1 v y) :=
        htSm.mul (hHuncSm.comp (((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id).prodMk (contDiff_const (c := y))))
      have hf0 : ContDiff ℝ ∞ (fun v : X => t v * H_unc 0 v y) :=
        htSm.mul (hHuncSm.comp (((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).prodMk (contDiff_const (c := y))))
      have h1 : iteratedFDeriv ℝ l (gU y) u =
          iteratedFDeriv ℝ l (fun v : X => (fun z => t z * H_unc 1 z y) (v - (d : ℝ) • y)) u -
            iteratedFDeriv ℝ l (fun v : X => t v * H_unc 0 v y) u :=
        iteratedFDeriv_sub_apply
          ((hf1.comp (contDiff_id.sub (contDiff_const (c := (d : ℝ) • y)))).contDiffAt.of_le (by simp))
          (hf0.contDiffAt.of_le (by simp))
      exact h1.trans (congrArg (· - _)
        (iteratedFDeriv_comp_sub (f := fun z => t z * H_unc 1 z y) l ((d : ℝ) • y) u))
    rw [hSubD]
    have hA := hS1.2 l hl (u - (d : ℝ) • y) (mem_univ _)
    have hB := hS0.2 l hl u (mem_univ _)
    calc
      (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (fun v => t v * H_unc 1 v y) (u - (d : ℝ) • y) -
          iteratedFDeriv ℝ l (fun v => t v * H_unc 0 v y) u‖
          ≤ (w : ℝ) ^ l * (‖iteratedFDeriv ℝ l (fun v => t v * H_unc 1 v y) (u - (d : ℝ) • y)‖ +
              ‖iteratedFDeriv ℝ l (fun v => t v * H_unc 0 v y) u‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg w.property.le l)
      _ = (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (fun v => t v * H_unc 1 v y) (u - (d : ℝ) • y)‖ +
            (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (fun v => t v * H_unc 0 v y) u‖ := mul_add _ _ _
      _ ≤ _ := add_le_add hA hB
      _ = envU y := by dsimp only [envU]; ring
  let rowsU : MaterialIntegralRows J_ord w univ volume gU :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => (hgUSm y).contDiffOn
      measurable := fun l _ u _ => (hgUCont l u).aestronglyMeasurable
      envelope := fun _ => envU
      nonnegative := fun _ _ => ae_of_all _ fun y => by dsimp only [envU]; positivity
      integrable := fun _ _ => (integrable_floor_gaussian n hcHalf).const_mul _
      bound := fun l hl => ae_of_all _ fun y u _ => hgUBd y l hl u }
  have hEqU : (fun u => Φ_uncut u - Φ_0 u) = fun u => ∫ y : X, gU y u := by
    funext u
    have hSh := shiftedBanachSource_original_volume
      (fun p : X × X => t p.1 * H_unc 1 p.1 p.2) d.property u
    have hInt1 : Integrable (fun y : X => t (u - (d : ℝ) • y) * H_unc 1 (u - (d : ℝ) • y) y) volume := by
      have hShC : Continuous (fun y : X => u - (d : ℝ) • y) :=
        continuous_const.sub (continuous_id.const_smul (d : ℝ))
      refine ((integrable_floor_gaussian n hcHalf).const_mul (B_t * M_F)).mono'
        ((htSm.continuous.comp hShC).mul
          (hHuncSm.continuous.comp ((continuous_const.prodMk hShC).prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      have ht0 : ‖t (u - (d : ℝ) • y)‖ ≤ B_t := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
      have hH0 : ‖H_unc 1 (u - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1Bd y 0 (Nat.zero_le _) _
      rw [norm_mul, mul_assoc]; exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
    have hInt0 : Integrable (fun y : X => t u * H_unc 0 u y) volume := by
      refine ((integrable_floor_gaussian n hcHalf).const_mul (B_t * M_F)).mono'
        (continuous_const.mul (hHuncSm.continuous.comp
          ((continuous_const.prodMk continuous_const).prodMk continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      have ht0 : ‖t u‖ ≤ B_t := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) u (mem_univ _)
      have hH0 : ‖H_unc 0 u y‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
        simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH0Bd y 0 (Nat.zero_le _) u
      rw [norm_mul, mul_assoc]; exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
    dsimp only [Φ_uncut, Φ_0, gU]
    rw [integral_sub hInt1 hInt0, integral_const_mul]
    simpa only [shiftedBanachSource, smul_eq_mul] using congrArg (· - t u * ∫ y : X, H_unc 0 u y) hSh.symm
  let gTot : X → X → ℝ := fun y u => gU y u + g_tail y u
  have hgTotAdd (y : X) (l : ℕ) (u : X) :
      iteratedFDeriv ℝ l (gTot y) u = iteratedFDeriv ℝ l (gU y) u + iteratedFDeriv ℝ l (g_tail y) u :=
    iteratedFDeriv_add_apply ((hgUSm y).contDiffAt.of_le (by simp)) ((hgtSm y).contDiffAt.of_le (by simp))
  let rowsTot : MaterialIntegralRows J_ord w univ volume gTot :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => ((hgUSm y).add (hgtSm y)).contDiffOn
      measurable := fun l _ u _ => by
        rw [show (fun y => iteratedFDeriv ℝ l (gTot y) u) =
            fun y => iteratedFDeriv ℝ l (gU y) u + iteratedFDeriv ℝ l (g_tail y) u from funext fun y => hgTotAdd y l u]
        exact ((hgUCont l u).add (hgtCont l u)).aestronglyMeasurable
      envelope := fun l y => envU y + rowsT.envelope l y
      nonnegative := fun l hl => by
        filter_upwards [rowsT.nonnegative l hl] with y hy
        have hU0 : 0 ≤ envU y := by dsimp only [envU]; positivity
        exact add_nonneg hU0 hy
      integrable := fun l hl => (rowsU.integrable l hl).add (rowsT.integrable l hl)
      bound := fun l hl => by
        filter_upwards [rowsT.bound l hl] with y hy u hu
        rw [hgTotAdd y l u]
        calc
          (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (gU y) u + iteratedFDeriv ℝ l (g_tail y) u‖
              ≤ (w : ℝ) ^ l * (‖iteratedFDeriv ℝ l (gU y) u‖ + ‖iteratedFDeriv ℝ l (g_tail y) u‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le l)
          _ = (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (gU y) u‖ + (w : ℝ) ^ l * ‖iteratedFDeriv ℝ l (g_tail y) u‖ :=
                mul_add _ _ _
          _ ≤ envU y + rowsT.envelope l y := add_le_add (hgUBd y l hl u) (hy u hu) }
  have hEqTot : (fun u => Φ_cut u - Φ_0 u) = fun u => ∫ y : X, gTot y u := by
    funext u
    have h1 := congrFun hSplitEq u
    change Φ_cut u - Φ_0 u = (Φ_uncut u - Φ_0 u) + ∫ y : X, g_tail y u at h1
    have hIntU : Integrable (fun y : X => gU y u) volume :=
      (continuousMultilinearCurryFin0 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        (rowsU.jet_integrable (Nat.zero_le _) (mem_univ u))
    have hIntT : Integrable (fun y : X => g_tail y u) volume :=
      (continuousMultilinearCurryFin0 ℝ X ℝ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
        (rowsT.jet_integrable (Nat.zero_le _) (mem_univ u))
    rw [h1, congrFun hEqU u]
    exact (integral_add hIntU hIntT).symm
  change iteratedFDeriv ℝ k (fun u => Φ_cut u - Φ_0 u) x =
    iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x +
      iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x
  rw [hEqTot, rowsTot.integral_jet hk (mem_univ x)]
  rw [show (fun y => iteratedFDeriv ℝ k (gTot y) x) =
      fun y => iteratedFDeriv ℝ k (gU y) x + iteratedFDeriv ℝ k (g_tail y) x from funext fun y => hgTotAdd y k x]
  rw [integral_add (rowsU.jet_integrable hk (mem_univ x)) (rowsT.jet_integrable hk (mem_univ x)),
    ← rowsU.integral_jet hk (mem_univ x), ← rowsT.integral_jet hk (mem_univ x), ← hEqU]

/-- **Pure Stage-A Continuum Transport Operator Price (`exists_univGrowingMenu_continuum_transport_price`)**:
Combines `univGrowingMenu_cutSlot_and_tail_price`, `continuum_transport_shift_jet_split`, and
`MaterialIntegralRows` for `windowDifference` (`cut - uncut`), yielding ONE pure Stage-A constant
`C_tr ≥ 0` bounding `WeightedJetBound J_ord w univ (Φ_cut - Φ_0)` by
`C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t` across ALL basis pairs `(i, j)`! -/
theorem exists_univGrowingMenu_continuum_transport_price {J : Type*} [Fintype J]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (plateauχ : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (coord : Fin n → X →L[ℝ] ℝ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd)
    (J_ord k_tail : ℕ) (L_q : ℝ) (hLq1 : 1 ≤ L_q) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let eb := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ (q : ℝ → X → MarkParam J n) (_hqSm : ContDiff ℝ ∞ (fun p : ℝ × X => q p.1 p.2))
        (t : X → ℝ) (_htSm : ContDiff ℝ ∞ t)
        (w d : Pos), (d : ℝ) ≤ (w : ℝ) →
        ∀ {h ν θ_tr B_t : ℝ}, h ∈ Ioc (0 : ℝ) 1 → 0 ≤ ν → 0 ≤ θ_tr → 0 ≤ B_t →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : X, q s x ∈ U.parameters) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 1 ≤ k → k ≤ J_ord + 1 → ∀ x : X,
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (q s) x‖ ≤ L_q) →
        (∀ s ∈ Icc (0 : ℝ) 1, WeightedJetBound J_ord w univ (fun x => deriv (fun r => q r x) s) (L_q * θ_tr)) →
        WeightedJetBound (J_ord + 1) w univ t B_t →
        ∀ i j : Fin n,
          let Φ_cut : X → ℝ := fun x =>
            ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z *
              (U.mark (q 1 z)).cutSlot χ coord (fun _ => 0) powers (h ^ ν) (siteOffset d x z) (eb i) (eb j)
          let Φ_0 : X → ℝ := fun x => t x * ∫ y : X, U.fullSlot (eb i) (eb j) (q 0 x, y)
          WeightedJetBound J_ord w univ (fun x => Φ_cut x - Φ_0 x)
            (C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t) := by
  intro U eb
  have hcHalf : 0 < c_pd / 2 := half_pos hc_pd
  have hLq0 : 0 ≤ L_q := zero_le_one.trans hLq1
  obtain ⟨C_slot, C_tail, hCslotPos, hCtailPos, hSlotBd, hTailBd⟩ :=
    univGrowingMenu_cutSlot_and_tail_price χ compactχ smoothχ plateauχ coord (fun _ => 0) powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd (J_ord + 1) k_tail
  obtain ⟨C_split, hCsplit0, hSplit⟩ := continuum_transport_shift_jet_split (n := n) (B := ℝ) J_ord hcHalf
  let I_c : ℝ := ∫ y : X, Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)
  have hIc0 : 0 ≤ I_c := integral_nonneg fun _ => (Real.exp_pos _).le
  let M_F : ℝ := ((J_ord + 1).factorial : ℝ) * C_slot * L_q ^ (J_ord + 1)
  let M_df : ℝ := (J_ord.factorial : ℝ) * C_slot * L_q ^ J_ord
  let M_s : ℝ := (2 : ℝ) ^ J_ord * M_df * L_q
  let M_tail : ℝ := (J_ord.factorial : ℝ) * C_tail * L_q ^ J_ord
  let C_cut : ℝ := ((J_ord + 1 : ℕ) : ℝ) * (2 : ℝ) ^ J_ord * M_tail * I_c
  let C_tr : ℝ := max (C_split * max M_F M_s) C_cut
  have hMF0 : 0 ≤ M_F := by dsimp only [M_F]; positivity
  have hMdf0 : 0 ≤ M_df := by dsimp only [M_df]; positivity
  have hMs0 : 0 ≤ M_s := by dsimp only [M_s]; positivity
  have hMtail0 : 0 ≤ M_tail := by dsimp only [M_tail]; positivity
  have hCcut0 : 0 ≤ C_cut := by dsimp only [C_cut]; positivity
  have hCtr0 : 0 ≤ C_tr := hCcut0.trans (le_max_right _ _)
  refine ⟨C_tr, hCtr0, ?_⟩
  intro q hqSm t htSm w d hdw h ν θ_tr B_t hh hν hθ hBt hqBox hqSpace hqDeriv htJet i j Φ_cut Φ_0
  -- Part 1: Uncut shift `Φ_uncut - Φ_0` via `continuum_transport_shift_jet_split`
  let F_slot : MarkParam J n × X → ℝ := U.fullSlot (eb i) (eb j)
  have hFslotSm : ContDiff ℝ ∞ F_slot := U.fullSlot_smooth (eb i) (eb j)
  let H_unc : ℝ → X → X → ℝ := fun s x y => F_slot (q s x, y)
  have hHuncSm : ContDiff ℝ ∞ (fun p : (ℝ × X) × X => H_unc p.1.1 p.1.2 p.2) :=
    hFslotSm.comp ((hqSm.comp contDiff_fst).prodMk contDiff_snd)
  have hSliceBd (y : X) (m : MarkParam J n) (hm : m ∈ U.parameters) (l : ℕ) (hl : l ≤ J_ord + 1) :
      ‖iteratedFDeriv ℝ l (fun m' : MarkParam J n => F_slot (m', y)) m‖ ≤
        C_slot * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
    let inlM : MarkParam J n →L[ℝ] MarkParam J n × X := ContinuousLinearMap.inl ℝ (MarkParam J n) X
    let Lj : ((MarkParam J n × X) [×l]→L[ℝ] ℝ) →L[ℝ] (MarkParam J n [×l]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin l => inlM)
    have hSl := material_affine_slice_jet F_slot hFslotSm ((0 : MarkParam J n), y) inlM m l
    have hArg : (fun m' : MarkParam J n => F_slot (((0 : MarkParam J n), y) + inlM m')) =
        fun m' => F_slot (m', y) := by funext m'; simp [inlM]
    have hPt : ((0 : MarkParam J n), y) + inlM m = (m, y) := by simp [inlM]
    rw [hArg, hPt] at hSl
    rw [hSl]
    have hNorm : ‖(iteratedFDeriv ℝ l F_slot (m, y)).compContinuousLinearMap (fun _ => inlM)‖ ≤
        ‖iteratedFDeriv ℝ l F_slot (m, y)‖ := by
      have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ l F_slot (m, y)) (fun _ : Fin l => inlM)
      have hInlNorm : ‖inlM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        simp [inlM, Prod.norm_def]
      have hProd : (∏ _a : Fin l, ‖inlM‖) ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hInlNorm
      calc
        _ ≤ ‖iteratedFDeriv ℝ l F_slot (m, y)‖ * ∏ _a : Fin l, ‖inlM‖ := h1
        _ ≤ ‖iteratedFDeriv ℝ l F_slot (m, y)‖ * 1 := mul_le_mul_of_nonneg_left hProd (norm_nonneg _)
        _ = _ := mul_one _
    exact hNorm.trans (hSlotBd i j m hm y l hl)
  have hH1Bd (y : X) (k : ℕ) (hk : k ≤ J_ord + 1) (x : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => H_unc 1 u y) x‖ ≤
        M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
    have hP := pull_weightedJet_along_path (N_ord := J_ord + 1) le_rfl hLq1 hqSm ⟨zero_le_one, le_rfl⟩
      hqBox hqSpace (F_m := fun m => F_slot (m, y)) (hFslotSm.comp (contDiff_id.prodMk contDiff_const))
      (mul_nonneg hCslotPos.le (Real.exp_pos _).le) (fun m hm l hl => hSliceBd y m hm l hl)
    exact (hP.2 k hk x (mem_univ x)).trans_eq (by dsimp only [M_F]; ring)
  have hHsBd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (y : X) (k : ℕ) (hk : k ≤ J_ord) (x : X) :
      (w : ℝ) ^ k * ‖deriv (fun r => iteratedFDeriv ℝ k (fun u => H_unc r u y) x) s‖ ≤
        M_s * θ_tr * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
    have hGySm : ContDiff ℝ ∞ (fun p : ℝ × X => H_unc p.1 p.2 y) :=
      hHuncSm.comp (contDiff_id.prodMk contDiff_const)
    rw [deriv_iteratedFDeriv_comm (fun r u => H_unc r u y) hGySm k s x]
    have hFmySm : ContDiff ℝ ∞ (fun m => F_slot (m, y)) :=
      hFslotSm.comp (contDiff_id.prodMk contDiff_const)
    have hDerEq : (fun u => deriv (fun r => H_unc r u y) s) =
        fun u => (fderiv ℝ (fun m => F_slot (m, y)) (q s u)) (deriv (fun r => q r u) s) := by
      funext u
      have h1 : HasDerivAt (fun r => q r u) (deriv (fun r => q r u) s) s :=
        ((hqSm.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact ((hFmySm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1).deriv
    rw [hDerEq]
    have hDfPull := pull_weightedJet_along_path (N_ord := J_ord) (by omega) hLq1 hqSm hs
      hqBox hqSpace (F_m := fderiv ℝ (fun m => F_slot (m, y))) (hFmySm.fderiv_right (m := ∞) (by simp))
      (mul_nonneg hCslotPos.le (Real.exp_pos _).le)
      (fun m hm l hl => by
        rw [norm_iteratedFDeriv_fderiv]
        exact hSliceBd y m hm (l + 1) (by omega))
    have hDfSm : ContDiff ℝ ∞ (fun u => fderiv ℝ (fun m => F_slot (m, y)) (q s u)) :=
      (hFmySm.fderiv_right (m := ∞) (by simp)).comp (hqSm.comp (contDiff_const.prodMk contDiff_id))
    have hDqSm : ContDiff ℝ ∞ (fun u => deriv (fun r => q r u) s) := by
      have hInl : ContDiff ℝ ∞ (fun u => fderiv ℝ (fun p : ℝ × X => q p.1 p.2) (s, u) (1, (0 : X))) :=
        ((hqSm.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
      have hEq : (fun u => deriv (fun r => q r u) s) =
          fun u => fderiv ℝ (fun p : ℝ × X => q p.1 p.2) (s, u) (1, (0 : X)) := by
        funext u
        have hLine : HasDerivAt (fun r : ℝ => (r, u)) ((1 : ℝ), (0 : X)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s u)
        exact ((hqSm.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hLine).deriv
      rw [hEq]
      exact hInl
    have hBil := JetBudget.bilinear isOpen_univ Subset.rfl
      (ContinuousLinearMap.id ℝ (MarkParam J n →L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le
      ⟨hDfSm.contDiffOn.of_le (by simp), hDfPull⟩
      ⟨hDqSm.contDiffOn.of_le (by simp), hqDeriv s hs⟩
    exact (hBil.2.2 k hk x (mem_univ x)).trans_eq (by dsimp only [M_s, M_df]; ring)
  have hUncutJet := hSplit H_unc hHuncSm t htSm w d hdw M_F M_s θ_tr B_t hMF0 hMs0 hθ hBt
    hH1Bd hHsBd htJet
  -- Part 2: Cutoff-tail shift `Φ_cut - Φ_uncut` via `MaterialIntegralRows` on `windowDifference`
  have hWinDiff (m : MarkParam J n) (ρ : ℝ) (y : X) :
      (U.mark m).windowDifference χ coord (fun _ => 0) powers (eb i) (eb j) ρ y =
        (U.mark m).cutSlot χ coord (fun _ => 0) powers ρ y (eb i) (eb j) -
          U.fullSlot (eb i) (eb j) (m, y) := by
    unfold GrowingPrimaryMenu.fullSlot PolynomialMark.cutSlot PolynomialMark.chartAmplitude
      PolynomialMark.windowDifference
    dsimp only [U, univGrowingMenu]
    simp only [↓reduceIte, zero_smul, plateauχ 0 (by simp), one_smul, mul_sub]
  let W_joint : (ℝ × MarkParam J n) × X → ℝ := fun p =>
    (U.mark p.1.2).windowDifference χ coord (fun _ => 0) powers (eb i) (eb j) p.1.1 p.2
  have hWjointSm : ContDiff ℝ ∞ W_joint := by
    have hMarkSm : PolynomialMarkSmooth (fun p : ℝ × MarkParam J n => U.mark p.2) :=
      ⟨U.smoothMark.width.comp contDiff_snd, U.smoothMark.weight.comp contDiff_snd,
        U.smoothMark.frequency.comp contDiff_snd, U.smoothMark.damping.comp contDiff_snd,
        U.smoothMark.chirp.comp contDiff_snd, fun l => (U.smoothMark.realCoeff l).comp contDiff_snd,
        fun l => (U.smoothMark.imagCoeff l).comp contDiff_snd⟩
    have h1 := PolynomialMark.cutSlot_joint
      (G := fun p : ℝ × MarkParam J n => U.mark p.2) hMarkSm
      χ smoothχ coord (fun _ => 0) powers (fun p : ℝ × MarkParam J n => p.1) contDiff_fst (eb i) (eb j)
    have h2 := PolynomialMark.cutSlot_joint
      (G := fun p : ℝ × MarkParam J n => U.mark p.2) hMarkSm
      χ smoothχ coord (fun _ => 0) powers (fun _ : ℝ × MarkParam J n => (0 : ℝ)) contDiff_const (eb i) (eb j)
    have hEqW : W_joint = fun p =>
        (U.mark p.1.2).cutSlot χ coord (fun _ => 0) powers p.1.1 p.2 (eb i) (eb j) -
          (U.mark p.1.2).cutSlot χ coord (fun _ => 0) powers 0 p.2 (eb i) (eb j) :=
      funext fun p => hWinDiff p.1.2 p.1.1 p.2
    rw [hEqW]
    exact h1.sub h2
  let g_tail : X → X → ℝ := fun y u =>
    t (u - (d : ℝ) • y) * W_joint ((h ^ ν, q 1 (u - (d : ℝ) • y)), y)
  have hgtSm (y : X) : ContDiff ℝ ∞ (g_tail y) :=
    (htSm.comp (contDiff_id.sub contDiff_const)).mul
      (hWjointSm.comp ((contDiff_const.prodMk
        ((hqSm.comp (contDiff_const.prodMk contDiff_id)).comp (contDiff_id.sub contDiff_const))).prodMk contDiff_const))
  have hgtCont (k : ℕ) (u : X) : Continuous (fun y : X => iteratedFDeriv ℝ k (g_tail y) u) := by
    let F_big : X × X → ℝ := fun p =>
      t (p.1 - (d : ℝ) • p.2) * W_joint ((h ^ ν, q 1 (p.1 - (d : ℝ) • p.2)), p.2)
    have hShift : ContDiff ℝ ∞ (fun p : X × X => p.1 - (d : ℝ) • p.2) :=
      contDiff_fst.sub (contDiff_snd.const_smul (d : ℝ))
    have hFbig : ContDiff ℝ ∞ F_big :=
      (htSm.comp hShift).mul
        (hWjointSm.comp ((contDiff_const.prodMk
          ((hqSm.comp (contDiff_const.prodMk contDiff_id)).comp hShift)).prodMk contDiff_snd))
    let Lj : ((X × X) [×k]→L[ℝ] ℝ) →L[ℝ] (X [×k]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => ContinuousLinearMap.inl ℝ X X)
    have hEq (y : X) : iteratedFDeriv ℝ k (g_tail y) u = Lj (iteratedFDeriv ℝ k F_big (u, y)) := by
      have hSl := material_affine_slice_jet F_big hFbig ((0 : X), y) (ContinuousLinearMap.inl ℝ X X) u k
      have hArg : (fun v : X => F_big (((0 : X), y) + ContinuousLinearMap.inl ℝ X X v)) = g_tail y := by
        funext v; simp [F_big, g_tail]
      have hPt : ((0 : X), y) + ContinuousLinearMap.inl ℝ X X u = (u, y) := by simp
      rw [hArg, hPt] at hSl; exact hSl
    rw [funext hEq]
    exact Lj.continuous.comp ((hFbig.iteratedFDeriv_right (m := ∞) (i := k) (by simp)).continuous.comp
      (continuous_const.prodMk continuous_id))
  let envT : X → ℝ := fun y =>
    (2 : ℝ) ^ J_ord * B_t * (h ^ ((k_tail : ℝ) * ν) * M_tail) * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)
  have hWSliceBd (y : X) (m : MarkParam J n) (hm : m ∈ U.parameters) (l : ℕ) (hl : l ≤ J_ord) :
      ‖iteratedFDeriv ℝ l (fun m' : MarkParam J n => W_joint ((h ^ ν, m'), y)) m‖ ≤
        h ^ ((k_tail : ℝ) * ν) * (C_tail * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2)) := by
    let inM : MarkParam J n →L[ℝ] (ℝ × MarkParam J n) × X :=
      (ContinuousLinearMap.inl ℝ (ℝ × MarkParam J n) X).comp (ContinuousLinearMap.inr ℝ ℝ (MarkParam J n))
    have hInMNorm : ‖inM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [inM, Prod.norm_def]
    have hSl := material_affine_slice_jet W_joint hWjointSm (((h ^ ν), (0 : MarkParam J n)), y) inM m l
    have hArg : (fun m' : MarkParam J n => W_joint ((((h ^ ν), (0 : MarkParam J n)), y) + inM m')) =
        fun m' => W_joint ((h ^ ν, m'), y) := by funext m'; simp [inM]
    have hPt : (((h ^ ν), (0 : MarkParam J n)), y) + inM m = ((h ^ ν, m), y) := by simp [inM]
    rw [hArg, hPt] at hSl
    rw [hSl]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ l W_joint ((h ^ ν, m), y)) (fun _ : Fin l => inM)
    have hProd : (∏ _a : Fin l, ‖inM‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hInMNorm
    have hNorm : ‖(iteratedFDeriv ℝ l W_joint ((h ^ ν, m), y)).compContinuousLinearMap (fun _ => inM)‖ ≤
        ‖iteratedFDeriv ℝ l W_joint ((h ^ ν, m), y)‖ := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ l W_joint ((h ^ ν, m), y)‖ * ∏ _a : Fin l, ‖inM‖ := h1
        _ ≤ ‖iteratedFDeriv ℝ l W_joint ((h ^ ν, m), y)‖ * 1 := mul_le_mul_of_nonneg_left hProd (norm_nonneg _)
        _ = _ := mul_one _
    exact hNorm.trans (hTailBd i j hh hν m hm y l (by omega))
  have hgtBd (y : X) (k : ℕ) (hk : k ≤ J_ord) (u : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (g_tail y) u‖ ≤ envT y := by
    have hWmySm : ContDiff ℝ ∞ (fun m' : MarkParam J n => W_joint ((h ^ ν, m'), y)) :=
      hWjointSm.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    have hWPull := pull_weightedJet_along_path (N_ord := J_ord) (by omega) hLq1 hqSm ⟨zero_le_one, le_rfl⟩
      hqBox hqSpace (F_m := fun m' => W_joint ((h ^ ν, m'), y)) hWmySm
      (mul_nonneg (Real.rpow_nonneg hh.1.le _) (mul_nonneg hCtailPos.le (Real.exp_pos _).le))
      (fun m hm l hl => hWSliceBd y m hm l hl)
    have hBase := (JetBudget.smul isOpen_univ Subset.rfl
      (⟨htSm.contDiffOn.of_le (by simp), ⟨htJet.1, fun l hl z _ => htJet.2 l (by omega) z (mem_univ z)⟩⟩ :
        JetBudget J_ord w univ univ t B_t)
      ⟨(hWmySm.comp (hqSm.comp (contDiff_const.prodMk contDiff_id))).contDiffOn.of_le (by simp), hWPull⟩).2
    have hCompSub : iteratedFDeriv ℝ k (g_tail y) u =
        iteratedFDeriv ℝ k (fun z => t z * W_joint ((h ^ ν, q 1 z), y)) (u - (d : ℝ) • y) :=
      iteratedFDeriv_comp_sub (f := fun z => t z * W_joint ((h ^ ν, q 1 z), y)) k ((d : ℝ) • y) u
    rw [hCompSub]
    exact (hBase.2 k hk (u - (d : ℝ) • y) (mem_univ _)).trans_eq (by dsimp only [envT, M_tail]; ring)
  let rowsT : MaterialIntegralRows J_ord w univ volume g_tail :=
    { openDomain := isOpen_univ
      regular := ae_of_all _ fun y => (hgtSm y).contDiffOn
      measurable := fun k _ u _ => (hgtCont k u).aestronglyMeasurable
      envelope := fun _ => envT
      nonnegative := fun _ _ => ae_of_all _ fun y => by
        dsimp only [envT]
        have hrp : 0 ≤ h ^ ((k_tail : ℝ) * ν) := Real.rpow_nonneg hh.1.le _
        positivity
      integrable := fun _ _ => (integrable_floor_gaussian n hcHalf).const_mul _
      bound := fun k hk => ae_of_all _ fun y u _ => hgtBd y k hk u }
  have hTailJet := rowsT.weighted
  have hTailPrice : rowsT.price = C_cut * h ^ ((k_tail : ℝ) * ν) * B_t := by
    change ∑ _k ∈ Finset.range (J_ord + 1), ∫ y : X, envT y = _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [envT, C_cut, I_c]
    rw [integral_const_mul]; ring
  -- Identify `(Φ_cut x - Φ_0 x) = (Φ_uncut x - Φ_0 x) + ∫ y, g_tail y x`
  let Φ_uncut : X → ℝ := fun x =>
    ((d : ℝ) ^ n)⁻¹ * ∫ z : X, t z * H_unc 1 z (siteOffset d x z)
  have hSplitEq : (fun x => Φ_cut x - Φ_0 x) =
      (fun x => Φ_uncut x - Φ_0 x) + (fun x => ∫ y : X, g_tail y x) := by
    funext x
    have hSh := shiftedBanachSource_original_volume
      (fun p : X × X => t p.1 * W_joint ((h ^ ν, q 1 p.1), p.2)) d.property x
    have hIntCut : Integrable (fun z : X => t z * (U.mark (q 1 z)).cutSlot χ coord (fun _ => 0) powers
        (h ^ ν) (siteOffset d x z) (eb i) (eb j)) volume := by
      have hIntTail : Integrable (fun z : X => t z * W_joint ((h ^ ν, q 1 z), siteOffset d x z)) volume := by
        have hShC : Continuous (fun y : X => x - (d : ℝ) • y) :=
          continuous_const.sub (continuous_id.const_smul (d : ℝ))
        have hgtValCont : Continuous (fun y : X => g_tail y x) :=
          (htSm.continuous.comp hShC).mul
            (hWjointSm.continuous.comp ((continuous_const.prodMk
              (hqSm.continuous.comp (continuous_const.prodMk hShC))).prodMk continuous_id))
        have h1 : Integrable (fun y : X => g_tail y x) volume :=
          rowsT.integrable 0 (Nat.zero_le _) |>.mono' hgtValCont.aestronglyMeasurable
            (ae_of_all _ fun y => by simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hgtBd y 0 (Nat.zero_le _) x)
        have hEqZ : (fun z : X => t z * W_joint ((h ^ ν, q 1 z), siteOffset d x z)) =
            (fun y : X => g_tail y x) ∘ (fun z : X => siteOffset d x z) := by
          funext z; dsimp only [g_tail, siteOffset, Function.comp_apply]
          have hSub : x - (d : ℝ) • ((d : ℝ)⁻¹ • (x - z)) = z := by
            rw [smul_smul, mul_inv_cancel₀ d.property.ne', one_smul]; abel
          rw [hSub]
        rw [hEqZ]
        have hAff : (fun z : X => siteOffset d x z) = fun z => (-(d : ℝ)⁻¹) • z + (d : ℝ)⁻¹ • x := by
          funext z; dsimp only [siteOffset]; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
        rw [hAff]
        exact h1.comp_add_right _ |>.comp_smul (neg_ne_zero.mpr (inv_ne_zero d.property.ne'))
      have hIntUnc : Integrable (fun z : X => t z * H_unc 1 z (siteOffset d x z)) volume := by
        have h1 : Integrable (fun y : X => t (x - (d : ℝ) • y) * H_unc 1 (x - (d : ℝ) • y) y) volume := by
          have hShC : Continuous (fun y : X => x - (d : ℝ) • y) :=
            continuous_const.sub ((continuous_const : Continuous fun _ : X => (d : ℝ)).smul continuous_id)
          refine ((integrable_floor_gaussian n hcHalf).const_mul (B_t * M_F)).mono'
            ((htSm.continuous.comp hShC).mul
              (hHuncSm.continuous.comp ((continuous_const.prodMk hShC).prodMk continuous_id))).aestronglyMeasurable
            (ae_of_all _ fun y => ?_)
          have ht0 : ‖t (x - (d : ℝ) • y)‖ ≤ B_t := by
            simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
          have hH0 : ‖H_unc 1 (x - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
            simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1Bd y 0 (Nat.zero_le _) _
          rw [norm_mul, mul_assoc]
          exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
        have hEqZ : (fun z : X => t z * H_unc 1 z (siteOffset d x z)) =
            (fun y : X => t (x - (d : ℝ) • y) * H_unc 1 (x - (d : ℝ) • y) y) ∘ (fun z : X => siteOffset d x z) := by
          funext z; dsimp only [siteOffset, Function.comp_apply]
          have hSub : x - (d : ℝ) • ((d : ℝ)⁻¹ • (x - z)) = z := by
            rw [smul_smul, mul_inv_cancel₀ d.property.ne', one_smul]; abel
          rw [hSub]
        rw [hEqZ]
        have hAff : (fun z : X => siteOffset d x z) = fun z => (-(d : ℝ)⁻¹) • z + (d : ℝ)⁻¹ • x := by
          funext z; dsimp only [siteOffset]; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
        rw [hAff]
        exact h1.comp_add_right _ |>.comp_smul (neg_ne_zero.mpr (inv_ne_zero d.property.ne'))
      refine (hIntUnc.add hIntTail).congr (ae_of_all _ fun z => ?_)
      dsimp only [Pi.add_apply, H_unc, F_slot, W_joint]
      rw [hWinDiff (q 1 z) (h ^ ν) (siteOffset d x z)]
      ring
    have hIntUnc : Integrable (fun z : X => t z * H_unc 1 z (siteOffset d x z)) volume := by
      have h1 : Integrable (fun y : X => t (x - (d : ℝ) • y) * H_unc 1 (x - (d : ℝ) • y) y) volume := by
        have hShC : Continuous (fun y : X => x - (d : ℝ) • y) :=
          continuous_const.sub ((continuous_const : Continuous fun _ : X => (d : ℝ)).smul continuous_id)
        refine ((integrable_floor_gaussian n hcHalf).const_mul (B_t * M_F)).mono'
          ((htSm.continuous.comp hShC).mul
            (hHuncSm.continuous.comp ((continuous_const.prodMk hShC).prodMk continuous_id))).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        have ht0 : ‖t (x - (d : ℝ) • y)‖ ≤ B_t := by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using htJet.2 0 (Nat.zero_le _) _ (mem_univ _)
        have hH0 : ‖H_unc 1 (x - (d : ℝ) • y) y‖ ≤ M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
          simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hH1Bd y 0 (Nat.zero_le _) _
        rw [norm_mul, mul_assoc]
        exact mul_le_mul ht0 hH0 (norm_nonneg _) hBt
      have hEqZ : (fun z : X => t z * H_unc 1 z (siteOffset d x z)) =
          (fun y : X => t (x - (d : ℝ) • y) * H_unc 1 (x - (d : ℝ) • y) y) ∘ (fun z : X => siteOffset d x z) := by
        funext z; dsimp only [siteOffset, Function.comp_apply]
        have hSub : x - (d : ℝ) • ((d : ℝ)⁻¹ • (x - z)) = z := by
          rw [smul_smul, mul_inv_cancel₀ d.property.ne', one_smul]; abel
        rw [hSub]
      rw [hEqZ]
      have hAff : (fun z : X => siteOffset d x z) = fun z => (-(d : ℝ)⁻¹) • z + (d : ℝ)⁻¹ • x := by
        funext z; dsimp only [siteOffset]; rw [smul_sub, neg_smul, sub_eq_add_neg, add_comm]
      rw [hAff]
      exact h1.comp_add_right _ |>.comp_smul (neg_ne_zero.mpr (inv_ne_zero d.property.ne'))
    change Φ_cut x - Φ_0 x = (Φ_uncut x - Φ_0 x) + ∫ y : X, g_tail y x
    have hDiff : Φ_cut x - Φ_uncut x = ∫ y : X, g_tail y x := by
      dsimp only [Φ_cut, Φ_uncut]
      rw [← mul_sub, ← integral_sub hIntCut hIntUnc]
      have hSubEq : (fun z : X => t z * (U.mark (q 1 z)).cutSlot χ coord (fun _ => 0) powers
          (h ^ ν) (siteOffset d x z) (eb i) (eb j) - t z * H_unc 1 z (siteOffset d x z)) =
          fun z => t z * W_joint ((h ^ ν, q 1 z), siteOffset d x z) := by
        funext z
        dsimp only [H_unc, F_slot, W_joint]
        rw [hWinDiff (q 1 z) (h ^ ν) (siteOffset d x z)]
        ring
      rw [hSubEq]
      simpa only [shiftedBanachSource, g_tail, smul_eq_mul] using hSh.symm
    linarith only [hDiff]
  -- Combine `Φ_uncut - Φ_0` and `∫ g_tail` via `continuum_transport_uncut_add_jet`
  have hH0Bd (y : X) (k : ℕ) (hk : k ≤ J_ord) (u : X) :
      (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun v => H_unc 0 v y) u‖ ≤
        M_F * Real.exp (-(c_pd / 2) * ‖y‖ ^ 2) := by
    have hP := pull_weightedJet_along_path (N_ord := J_ord + 1) le_rfl hLq1 hqSm ⟨le_rfl, zero_le_one⟩
      hqBox hqSpace (F_m := fun m => F_slot (m, y)) (hFslotSm.comp (contDiff_id.prodMk contDiff_const))
      (mul_nonneg hCslotPos.le (Real.exp_pos _).le) (fun m hm l hl => hSliceBd y m hm l hl)
    exact (hP.2 k (by omega) u (mem_univ u)).trans_eq (by dsimp only [M_F]; ring)
  have hdw0 : 0 ≤ (d : ℝ) / (w : ℝ) := div_nonneg d.property.le w.property.le
  have hrp0 : 0 ≤ h ^ ((k_tail : ℝ) * ν) := Real.rpow_nonneg hh.1.le _
  refine ⟨by positivity, fun k hk x hx => ?_⟩
  have hAddD : iteratedFDeriv ℝ k (fun u => Φ_cut u - Φ_0 u) x =
      iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x +
        iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x :=
    continuum_transport_uncut_add_jet hcHalf hMF0 hBt H_unc hHuncSm t htSm htJet hH1Bd hH0Bd
      g_tail hgtSm hgtCont rowsT Φ_cut hSplitEq hk x
  rw [hAddD]
  have hB1 : (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x‖ ≤
      C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) * B_t := by
    simpa only [Φ_uncut, Φ_0, smul_eq_mul] using hUncutJet.2 k hk x hx
  have hB2 : (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x‖ ≤
      C_cut * h ^ ((k_tail : ℝ) * ν) * B_t := by
    simpa only [hTailPrice] using hTailJet.2 k hk x hx
  have hMFle : M_F ≤ max M_F M_s := le_max_left _ _
  have hMsle : M_s ≤ max M_F M_s := le_max_right _ _
  have hC1 : C_split * max M_F M_s ≤ C_tr := le_max_left _ _
  have hC2 : C_cut ≤ C_tr := le_max_right _ _
  have hStep :
      C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) * B_t + C_cut * h ^ ((k_tail : ℝ) * ν) * B_t ≤
        C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t := by
    have hA : C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) ≤
        C_tr * ((d : ℝ) / (w : ℝ) + θ_tr) := by
      have hInner : M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr ≤ max M_F M_s * ((d : ℝ) / (w : ℝ) + θ_tr) := by
        nlinarith only [hMFle, hMsle, hdw0, hθ]
      calc
        C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr)
            ≤ C_split * (max M_F M_s * ((d : ℝ) / (w : ℝ) + θ_tr)) :=
              mul_le_mul_of_nonneg_left hInner hCsplit0
        _ = (C_split * max M_F M_s) * ((d : ℝ) / (w : ℝ) + θ_tr) := by ring
        _ ≤ C_tr * ((d : ℝ) / (w : ℝ) + θ_tr) := mul_le_mul_of_nonneg_right hC1 (add_nonneg hdw0 hθ)
    have hB : C_cut * h ^ ((k_tail : ℝ) * ν) ≤ C_tr * h ^ ((k_tail : ℝ) * ν) :=
      mul_le_mul_of_nonneg_right hC2 hrp0
    nlinarith only [hA, hB, hBt]
  calc
    (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x +
        iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x‖
        ≤ (w : ℝ) ^ k * (‖iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x‖ +
            ‖iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le k)
    _ = (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => Φ_uncut u - Φ_0 u) x‖ +
          (w : ℝ) ^ k * ‖iteratedFDeriv ℝ k (fun u => ∫ y : X, g_tail y u) x‖ := mul_add _ _ _
    _ ≤ C_split * (M_F * ((d : ℝ) / (w : ℝ)) + M_s * θ_tr) * B_t +
          C_cut * h ^ ((k_tail : ℝ) * ν) * B_t := add_le_add hB1 hB2
    _ ≤ C_tr * ((d : ℝ) / (w : ℝ) + θ_tr + h ^ ((k_tail : ℝ) * ν)) * B_t := hStep

end ContinuumTransportOperator

#print axioms convex_compactMarkBox
#print axioms smooth_convex_extension_in_compactMarkBox
#print axioms cutSlot_zero_width_of_const_poly
#print axioms globalNativeTaylorMark_zero_fullSlot_integral_eq
#print axioms deriv_iteratedFDeriv_comm
#print axioms exists_univGrowingMenu_continuum_transport_price

end CriticalEmbedding.Feedback.Neon2MainContinuumKernel
