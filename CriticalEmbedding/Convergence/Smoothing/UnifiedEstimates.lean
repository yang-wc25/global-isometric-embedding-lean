import CriticalEmbedding.Convergence.Smoothing.Approximation

/-!
One elected kernel for all the low bounds, high gains and Taylor errors.

These are the actual Euclidean estimates entering the chart construction at
TeX 3440–3455 and 3541–3556. The same `smoothingKernel d M` is used for
ambient displacements and tensor components of any Banach target space.
The manifold partition and coordinate transport costs remain explicit.
-/

noncomputable section
open MeasureTheory GlobalEmbedding.Offline Set
open scoped ContDiff

namespace CriticalEmbedding.Convergence.Smoothing

theorem smoothingKernel_L1_le_two (d M : ℕ) :
    (∫ y, |smoothingKernel d M y|) ≤ 2 := by
  have h := (smoothingKernel_spec d M).2.2.2.2.1
  have hp : ((1 : ℝ) / 2) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smoothingKernel_low_jet_bound (d M k : ℕ) {b : ℝ} (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M), x - b • y ∈ V)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ≤ k, ∀ z ∈ V, ‖iteratedFDeriv ℝ j f z‖ ≤ B) :
    ∀ j ≤ k, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ j (nativeConvolution volume (smoothingKernel d M) b f) x‖ ≤ 2 * B := by
  have h := smoothingKernel_spec d M
  exact nativeConvolution_low_jet_le volume h.1 h.2.1 hb hU hV hf hbuffer k
    hB0 (smoothingKernel_L1_le_two d M) hB

theorem smoothingKernel_high_jet_bound (d M base j : ℕ) {b : ℝ} (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M), x - b • y ∈ V)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ base f z‖ ≤ B) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ (j + base) (nativeConvolution volume (smoothingKernel d M) b f) x‖ ≤
      B * (b⁻¹)^j * ∫ y, ‖iteratedFDeriv ℝ j (smoothingKernel d M) y‖ := by
  have h := smoothingKernel_spec d M
  exact nativeConvolution_shifted_gain volume h.1 h.2.1 hb hU hV hf hbuffer
    base j hB0 hB hx

theorem smoothingKernel_jet_error_bound (d M n j : ℕ) (hn : n ≤ M + 2)
    {b : ℝ} (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (n + 1 + j) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (nativeConvolution volume (smoothingKernel d M) b f) x -
      iteratedFDeriv ℝ j f x‖ ≤ 2 * B * b ^ (n + 1) := by
  obtain ⟨hs, hc, hball, hmass, _, hmom, _⟩ := smoothingKernel_spec d M
  have h := nativeConvolution_jet_error_le_L1 volume hs hc hmass hball (M+2) n j hn
    hmom hb hU hV hf hbuffer hx hB0 (smoothingKernel_L1_le_two d M) hB
  have hfact : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact h.trans (by
    calc
      _ ≤ (B * b ^ (n + 1)) * 2 :=
        mul_le_mul_of_nonneg_right (div_le_self (by positivity) hfact) (by norm_num)
      _ = _ := by ring)

/-- Every observed derivative of the tensor-component error has the exact
power M-i. At i=M the direct two-term bound supplies the endpoint. -/
theorem smoothingKernel_tensor_error (d M i : ℕ) (hi : i ≤ M)
    {b : ℝ} (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ M f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ i (nativeConvolution volume (smoothingKernel d M) b f) x -
      iteratedFDeriv ℝ i f x‖ ≤ 3 * B * b ^ (M - i) := by
  by_cases htop : i = M
  · subst i
    have hs := smoothingKernel_spec d M
    have h := nativeConvolution_jet_error_direct volume hs.1 hs.2.1 hb hU hV hf
      (by
        intro z hz y hy
        simpa only [one_smul] using hbuffer z hz y hy 1 (by simp))
      M hx (hUV hx) B hB
    have hl : (∫ y, |smoothingKernel d M y|) + 1 ≤ 3 := by
      linarith [smoothingKernel_L1_le_two d M]
    simpa only [Nat.sub_self, pow_zero, mul_one] using
      h.trans (mul_le_mul_of_nonneg_right hl hB0)
  · let n := M - i - 1
    have hn : n ≤ M + 2 := by dsimp [n]; omega
    have hq : n + 1 = M - i := by dsimp [n]; omega
    have htotal : n + 1 + i = M := by omega
    have h := smoothingKernel_jet_error_bound d M n i hn hb hU hV hf hbuffer hx hB0
      (fun z hz => (congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k f z‖ ≤ B) htotal).mpr (hB z hz))
    rw [hq] at h
    apply h.trans
    nlinarith [mul_nonneg hB0 (pow_nonneg hb.le (M-i))]

/-- The first derivative of the displacement discrepancy has two additional
powers, and it uses the available source derivative of order M+3 exactly. -/
theorem smoothingKernel_displacement_error (d M i : ℕ) (hi : i ≤ M)
    {b : ℝ} (hb : 0 < b)
    {f : EuclideanSpace ℝ (Fin d) → F} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hbuffer : ∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel d M),
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ V)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ V, ‖iteratedFDeriv ℝ (M + 3) f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ (i + 1) (nativeConvolution volume (smoothingKernel d M) b f) x -
      iteratedFDeriv ℝ (i + 1) f x‖ ≤ 2 * B * b ^ (M + 2 - i) := by
  let n := M + 1 - i
  have hn : n ≤ M + 2 := by dsimp [n]; omega
  have hq : n + 1 = M + 2 - i := by dsimp [n]; omega
  have htotal : n + 1 + (i + 1) = M + 3 := by omega
  have h := smoothingKernel_jet_error_bound d M n (i+1) hn hb hU hV hf hbuffer hx hB0
    (fun z hz => (congrArg (fun k : ℕ => ‖iteratedFDeriv ℝ k f z‖ ≤ B) htotal).mpr (hB z hz))
  simpa only [hq] using h

#print axioms smoothingKernel_L1_le_two
#print axioms smoothingKernel_low_jet_bound
#print axioms smoothingKernel_high_jet_bound
#print axioms smoothingKernel_jet_error_bound
#print axioms smoothingKernel_tensor_error
#print axioms smoothingKernel_displacement_error

end CriticalEmbedding.Convergence.Smoothing
