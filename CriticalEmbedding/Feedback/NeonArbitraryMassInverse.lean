import CriticalEmbedding.Convergence.PhysicalMixedQuarticChain

/-!
# Arbitrary-mass integer word inverse via single-letter phase collapse

By collapsing any finite integer word `m : κ →₀ ℤ` with `∑ l ∈ m.support, |(m l : ℝ)| ≤ M`
into the single-letter phase `ψ y := ∑ l ∈ m.support, ((m l : ℝ) * (w / λ l)) * φ l y` at
wavelength `w` (`m' = Finsupp.single () 1`, mass `1 ≤ 4`), the canonical upstream integer
word solver `exists_combinedIntegerWord_of_geometry` at rescaled phase bounds `(M * P₀, M * P₁)`
produces the exact same `PlacedIntegerMode` (`carrier`, `positions`, `transport`, `mode`) for
any mass cap `M ≥ 0`.

This eliminates the hardcoded `mass ≤ 4` obstruction for both degree-2 carrier weights
(`U + y • B`, `2 * d₀ = 4`, natively compatible with `MixedIntegerWord.Raw`) and degree-3
carrier weights (`U + x • C + y • B`, `2 * d₀ = 6`, full fourth-order polarization wings).
-/

noncomputable section

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing CriticalEmbedding.Phase1

namespace NeonHighDegreeCarrier

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev nhdcDualSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := ℝ)

attribute [local instance 2300] nhdcDualSeminorm

private abbrev nhdcFormSeminorm (n : ℕ) : SeminormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := E n) (F := E n →L[ℝ] ℝ)

attribute [local instance 2300] nhdcFormSeminorm

/-! ### Section 1: Arbitrary-mass integer word inverse via single-letter phase collapse -/

section ArbitraryMassInverse

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private def congrPlacedIntegerMode {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ, Eu n) ∞ M]
    {G : M → Eu (criticalDim n)} {e : OpenPartialHomeomorph M (Eu n)}
    {Ω Z K : Set (Eu n)} (openΩ : IsOpen Ω) (hZ : Z ⊆ Ω)
    {σ w : ℝ} {grade : ℕ} {v t a : ℝ}
    {carrier₁ carrier₂ : Eu n → ℂ} {principal : Eu n → Eu n → Eu n → ℂ}
    {transport₁ transport₂ : Eu n → Eu n → Eu n → ℂ}
    {UR₁ UR₂ UI₁ UI₂ : Eu n → Eu (criticalDim n)}
    (hcarrier : EqOn carrier₁ carrier₂ Ω)
    (htrans : ∀ u d, EqOn (transport₁ u d) (transport₂ u d) Ω)
    (hUR : EqOn UR₁ UR₂ Ω) (hUI : EqOn UI₁ UI₂ Ω)
    (Q : PlacedIntegerMode G e Ω Z K σ w grade v t a carrier₁ principal transport₁ UR₁ UI₁) :
    PlacedIntegerMode G e Ω Z K σ w grade v t a carrier₂ principal transport₂ UR₂ UI₂ where
  mode := Q.mode
  realPlacement := by
    rw [Q.realPlacement]
    congr 1
    funext x
    change Ω.indicator UR₁ (e x) = Ω.indicator UR₂ (e x)
    exact congrFun (Set.indicator_congr hUR) (e x)
  imagPlacement := by
    rw [Q.imagPlacement]
    congr 1
    funext x
    change Ω.indicator UI₁ (e x) = Ω.indicator UI₂ (e x)
    exact congrFun (Set.indicator_congr hUI) (e x)
  imagSmooth := Q.imagSmooth
  realSupport := Q.realSupport
  imagSupport := Q.imagSupport
  sampled := Q.sampled
  transportRegular := fun u d ↦
    (Q.transportRegular u d).congr fun y hy ↦ by rw [hcarrier hy, htrans u d hy]
  transportBound := fun δ hδ u d i hi z hz ↦ by
    have heq : (fun y ↦ w * (carrier₁ y * transport₁ u d y).re) =ᶠ[𝓝 z]
        (fun y ↦ w * (carrier₂ y * transport₂ u d y).re) :=
      Filter.eventuallyEq_of_mem (openΩ.mem_nhds (hZ hz)) fun y hy ↦ by
        rw [hcarrier hy, htrans u d hy]
    rw [← (heq.iteratedFDeriv ℝ i).eq_of_nhds]
    exact Q.transportBound δ hδ u d i hi z hz
  metric := fun z hz u d ↦ by
    rw [← hcarrier hz, ← htrans u d hz]
    exact Q.metric z hz u d

private theorem collapsedPhase_carrier_eq {idx : Type*} {n : ℕ}
    (m : idx →₀ ℤ) (φ : idx → Eu n → ℝ) (wavelength : idx → ℝ) {w : ℝ} (hw : 0 < w) (y : Eu n) :
    let ψ : Eu n → ℝ := fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z
    let m' : Unit →₀ ℤ := Finsupp.single () 1
    (∏ l ∈ m'.support, Complex.exp (Complex.I * ((ψ y / w : ℝ) : ℂ)) ^ (m' l)) =
      ∏ l ∈ m.support, Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l) := by
  classical
  intro ψ m'
  have hsupp : m'.support = {()} := Finsupp.support_single () (one_ne_zero : (1 : ℤ) ≠ 0)
  rw [hsupp, Finset.prod_singleton]
  have hm1 : m' () = 1 := Finsupp.single_eq_same
  rw [hm1, zpow_one]
  have hdiv : ψ y / w = ∑ l ∈ m.support, (m l : ℝ) * (φ l y / wavelength l) := by
    dsimp only [ψ]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hw0 : w ≠ 0 := hw.ne'
    field_simp
  rw [hdiv]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [← Complex.exp_int_mul]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, div_eq_mul_inv]
  ac_rfl

private theorem collapsedPhase_fderiv_eq {idx : Type*} {n : ℕ}
    (s : Finset idx) (c : idx → ℝ) (φ : idx → Eu n → ℝ) {Ω : Set (Eu n)}
    (openΩ : IsOpen Ω) (hφ : ∀ l ∈ s, ContDiffOn ℝ ∞ (φ l) Ω) {y : Eu n} (hy : y ∈ Ω) :
    fderiv ℝ (fun z ↦ ∑ l ∈ s, c l * φ l z) y = ∑ l ∈ s, c l • fderiv ℝ (φ l) y := by
  have hd (l : idx) (hl : l ∈ s) : HasFDerivAt (fun z ↦ c l * φ l z) (c l • fderiv ℝ (φ l) y) y := by
    have hdiff : DifferentiableAt ℝ (φ l) y :=
      ((hφ l hl).contDiffAt (openΩ.mem_nhds hy)).differentiableAt (by simp)
    exact hdiff.hasFDerivAt.const_smul (c l)
  exact (HasFDerivAt.fun_sum hd).fderiv

private theorem iteratedFDeriv_finset_sum_smul {idx E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset idx) (c : idx → ℝ) (f : idx → E → F) (k : ℕ) (x : E)
    (hf : ∀ l ∈ s, ContDiffAt ℝ k (f l) x) :
    iteratedFDeriv ℝ k (fun y ↦ ∑ l ∈ s, c l • f l y) x =
      ∑ l ∈ s, c l • iteratedFDeriv ℝ k (f l) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change iteratedFDeriv ℝ k (fun _ : E ↦ (0 : F)) x = 0
    cases k with
    | zero =>
      ext v
      simp
    | succ k =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
      rfl
  | @insert a s ha ih =>
    have hfa : ContDiffAt ℝ k (c a • f a) x :=
      (hf a (Finset.mem_insert_self a s)).const_smul (c a)
    have hfs : ContDiffAt ℝ k (fun y ↦ ∑ l ∈ s, c l • f l y) x :=
      ContDiffAt.sum fun l hl ↦ (hf l (Finset.mem_insert_of_mem hl)).const_smul (c l)
    have hfun : (fun y ↦ ∑ l ∈ insert a s, c l • f l y) =
        (c a • f a) + (fun y ↦ ∑ l ∈ s, c l • f l y) := by
      funext y
      exact Finset.sum_insert ha
    rw [hfun, iteratedFDeriv_add_apply hfa hfs,
      iteratedFDeriv_const_smul_apply (hf a (Finset.mem_insert_self a s)),
      ih (fun l hl ↦ hf l (Finset.mem_insert_of_mem hl)), Finset.sum_insert ha]

private theorem collapsedPhase_contDiffOn {idx : Type*} {n : ℕ}
    (s : Finset idx) (c : idx → ℝ) (φ : idx → Eu n → ℝ) {Ω : Set (Eu n)}
    (hφ : ∀ l ∈ s, ContDiffOn ℝ ∞ (φ l) Ω) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑ l ∈ s, c l * φ l z) Ω := by
  have hsum : ContDiffOn ℝ ∞ (fun z ↦ ∑ l ∈ s, c l • φ l z) Ω :=
    ContDiffOn.sum fun l hl ↦ (hφ l hl).const_smul (c l)
  simpa only [smul_eq_mul] using hsum

private theorem collapsedPhase_fderiv_bound {idx : Type*} {n : ℕ}
    (m : idx →₀ ℤ) (φ : idx → Eu n → ℝ) (wavelength : idx → ℝ)
    {Ω : Set (Eu n)} (openΩ : IsOpen Ω) {w M P₀ : ℝ}
    (hw : 0 < w) (hP₀ : 0 ≤ P₀) (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ M)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    {x : Eu n} (hx : x ∈ Ω) (hφ₀ : ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) :
    ‖fderiv ℝ (fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z) x‖ ≤ M * P₀ := by
  rw [collapsedPhase_fderiv_eq m.support _ φ openΩ hφ hx]
  calc
    ‖∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x‖
      ≤ ∑ l ∈ m.support, ‖((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) x‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ m.support, |(m l : ℝ)| * P₀ := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hwl : 0 < wavelength l := hw.trans_le (hfast l hl)
        have hratio_nn : 0 ≤ w / wavelength l := div_nonneg hw.le hwl.le
        have hratio_le : w / wavelength l ≤ 1 := (div_le_one hwl).mpr (hfast l hl)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio_nn]
        calc
          |(m l : ℝ)| * (w / wavelength l) * ‖fderiv ℝ (φ l) x‖
            ≤ |(m l : ℝ)| * 1 * P₀ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _))
                (hφ₀ l hl) (norm_nonneg _) (by positivity)
          _ = |(m l : ℝ)| * P₀ := by ring
    _ = (∑ l ∈ m.support, |(m l : ℝ)|) * P₀ := (Finset.sum_mul _ _ _).symm
    _ ≤ M * P₀ := mul_le_mul_of_nonneg_right hm hP₀

private theorem collapsedPhase_iteratedFDeriv_bound {idx : Type*} {n : ℕ}
    (m : idx →₀ ℤ) (φ : idx → Eu n → ℝ) (wavelength : idx → ℝ)
    {Ω : Set (Eu n)} (openΩ : IsOpen Ω) {ell w M P₁ Δ : ℝ}
    (hell : 0 ≤ ell) (hw : 0 < w) (hP₁ : 0 ≤ P₁) (hΔ : 0 ≤ Δ)
    (hfast : ∀ l ∈ m.support, w ≤ wavelength l)
    (hm : (∑ l ∈ m.support, |(m l : ℝ)|) ≤ M)
    (hφ : ∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω)
    {i : ℕ} {x : Eu n} (hx : x ∈ Ω)
    (hφ₁ : ∀ l ∈ m.support, ell ^ i * ‖iteratedFDeriv ℝ (i + 1) (φ l) x‖ ≤ P₁ * Δ) :
    ell ^ i * ‖iteratedFDeriv ℝ (i + 1)
      (fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z) x‖ ≤ (M * P₁) * Δ := by
  have hca (l : idx) (hl : l ∈ m.support) : ContDiffAt ℝ (i + 1 : ℕ) (φ l) x :=
    ((hφ l hl).contDiffAt (openΩ.mem_nhds hx)).of_le (by simp)
  have heq : (fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z) =
      fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • φ l z := by
    funext z; simp only [smul_eq_mul]
  rw [heq, iteratedFDeriv_finset_sum_smul m.support _ φ (i + 1) x hca]
  calc
    ell ^ i * ‖∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) • iteratedFDeriv ℝ (i + 1) (φ l) x‖
      ≤ ell ^ i * ∑ l ∈ m.support,
          ‖((m l : ℝ) * (w / wavelength l)) • iteratedFDeriv ℝ (i + 1) (φ l) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hell i)
    _ = ∑ l ∈ m.support,
          ell ^ i * ‖((m l : ℝ) * (w / wavelength l)) • iteratedFDeriv ℝ (i + 1) (φ l) x‖ :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ m.support, |(m l : ℝ)| * (P₁ * Δ) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hwl : 0 < wavelength l := hw.trans_le (hfast l hl)
        have hratio_nn : 0 ≤ w / wavelength l := div_nonneg hw.le hwl.le
        have hratio_le : w / wavelength l ≤ 1 := (div_le_one hwl).mpr (hfast l hl)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio_nn]
        calc
          ell ^ i * (|(m l : ℝ)| * (w / wavelength l) * ‖iteratedFDeriv ℝ (i + 1) (φ l) x‖)
            = |(m l : ℝ)| * (w / wavelength l) * (ell ^ i * ‖iteratedFDeriv ℝ (i + 1) (φ l) x‖) := by ring
          _ ≤ |(m l : ℝ)| * 1 * (P₁ * Δ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hratio_le (abs_nonneg _))
                (hφ₁ l hl) (by positivity) (by positivity)
          _ = |(m l : ℝ)| * (P₁ * Δ) := by ring
    _ = (∑ l ∈ m.support, |(m l : ℝ)|) * (P₁ * Δ) := (Finset.sum_mul _ _ _).symm
    _ ≤ M * (P₁ * Δ) := mul_le_mul_of_nonneg_right hm (mul_nonneg hP₁ hΔ)
    _ = (M * P₁) * Δ := by ring

private theorem packetLeviCivitaForm_eqOn {n : ℕ} {G : Eu n → Eu (criticalDim n)}
    {Ω : Set (Eu n)} (openΩ : IsOpen Ω) {C₁ C₂ : Eu n → Eu n} (hC : EqOn C₁ C₂ Ω) :
    EqOn (packetLeviCivitaForm G C₁) (packetLeviCivitaForm G C₂) Ω := by
  intro y hy
  have hgerm : C₁ =ᶠ[𝓝 y] C₂ := Filter.eventuallyEq_of_mem (openΩ.mem_nhds hy) hC
  have hdf : fderiv ℝ C₁ y = fderiv ℝ C₂ y := hgerm.fderiv_eq
  ext a b
  change inner ℝ (fderiv ℝ C₁ y a) b + inner ℝ (fderiv ℝ C₁ y b) a -
      2 * inner ℝ _ (C₁ y) =
    inner ℝ (fderiv ℝ C₂ y a) b + inner ℝ (fderiv ℝ C₂ y b) a -
      2 * inner ℝ _ (C₂ y)
  rw [hdf, hC hy]

private theorem integerReturnCovectors_eqOn {S : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (B : Eu n → S →L[ℝ] Eu k)
    {mixed₁ mixed₂ : (y : Eu n) → StrongDual ℝ (Eu n) →L[ℝ] StrongDual ℝ (B y).ker}
    {T₁ T₂ : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S)}
    {Ω : Set (Eu n)} (hmixed : ∀ y ∈ Ω, mixed₁ y = mixed₂ y)
    (hT1 : EqOn T₁.1 T₂.1 Ω) (hT2 : EqOn T₁.2 T₂.2 Ω) :
    EqOn (integerReturnCovectors B mixed₁ T₁).1 (integerReturnCovectors B mixed₂ T₂).1 Ω ∧
    EqOn (integerReturnCovectors B mixed₁ T₁).2 (integerReturnCovectors B mixed₂ T₂).2 Ω := by
  constructor <;> intro y hy <;>
    simp only [integerReturnCovectors, hmixed y hy, hT1 hy, hT2 hy]

private theorem integerReturnRows_eqOn {S : Type*} {n k : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (w : ℝ) (G : Eu n → Eu (criticalDim n))
    (B : Eu n → S →L[ℝ] Eu k)
    {mixed₁ mixed₂ : (y : Eu n) → StrongDual ℝ (Eu n) →L[ℝ] StrongDual ℝ (B y).ker}
    (T : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S))
    {Ω : Set (Eu n)} (openΩ : IsOpen Ω) (hmixed : ∀ y ∈ Ω, mixed₁ y = mixed₂ y) :
    ∀ d : ℕ,
      EqOn (integerReturnRows j w G B mixed₁ T d).1 (integerReturnRows j w G B mixed₂ T d).1 Ω ∧
      EqOn (integerReturnRows j w G B mixed₁ T d).2 (integerReturnRows j w G B mixed₂ T d).2 Ω := by
  intro d
  induction d with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ d ih =>
    have hcov := integerReturnCovectors_eqOn B hmixed ih.1 ih.2
    have hlc1 := packetLeviCivitaForm_eqOn (G := G) openΩ hcov.1
    have hlc2 := packetLeviCivitaForm_eqOn (G := G) openΩ hcov.2
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · change ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G _ y) =
        ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G _ y)
      rw [hlc1 hy]
    · change ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G _ y) =
        ((-w) • integerFeedbackStressRead j) (packetLeviCivitaForm G _ y)
      rw [hlc2 hy]

private theorem integerCarrierEnvelopes_eqOn {S : Type*} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    {ξ₁ ξ₂ : Eu n → StrongDual ℝ (Eu n)}
    (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
    (B : Eu n → S →L[ℝ] Eu q)
    (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
    (strength : Eu n → Eu q →L[ℝ] Eu q)
    (G : Eu n → Eu (criticalDim n)) (μ w : ℝ)
    {T₁ T₂ : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S)}
    {Ω : Set (Eu n)} (hξ : EqOn ξ₁ ξ₂ Ω) (hT1 : EqOn T₁.1 T₂.1 Ω) (hT2 : EqOn T₁.2 T₂.2 Ω) :
    EqOn (integerCarrierEnvelopes j ξ₁ H B frame strength G μ w T₁).1
         (integerCarrierEnvelopes j ξ₂ H B frame strength G μ w T₂).1 Ω ∧
    EqOn (integerCarrierEnvelopes j ξ₁ H B frame strength G μ w T₁).2
         (integerCarrierEnvelopes j ξ₂ H B frame strength G μ w T₂).2 Ω := by
  have hcov := integerReturnCovectors_eqOn B
    (fun y hy ↦ congrArg (normedMixedStressPencil j (B y)) (hξ hy)) hT1 hT2
  constructor <;> intro y hy <;>
    simp only [integerCarrierEnvelopes, hξ hy, hcov.1 hy, hcov.2 hy, hT1 hy, hT2 hy]

/-- Arbitrary-mass generalization of `exists_combinedIntegerWord_of_geometry`:
replaces `(∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4` by an arbitrary mass bound `M ≥ 0`
via single-letter phase collapse, producing the *exact* same `PlacedIntegerMode`. -/
theorem exists_combinedIntegerWord_of_geometry_at_mass
    {«ι» J S F Nₘ : Type*} {n k : ℕ}
    [TopologicalSpace Nₘ] [T2Space Nₘ] [ChartedSpace (Eu n) Nₘ] [IsManifold 𝓘(ℝ, Eu n) ∞ Nₘ]
    [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)) (β : Module.Basis J ℝ (StrongDual ℝ (Eu n))) (u : Module.Basis J ℝ F)
    (grade depth : ℕ) (M P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hM : 0 ≤ M) (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ κ price : ℝ, 1 ≤ κ ∧ 0 ≤ price ∧
    let N := grade + 3 + depth
    ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
    ∀ (Ω Z : Set (Eu n)), IsOpen Ω → Z ⊆ Ω →
    ∀ (m : «ι» →₀ ℤ) (φ : «ι» → Eu n → ℝ) (wavelength : «ι» → ℝ) (w : ℝ),
    0 < w → w ≤ 1 → w ≤ ell → (∀ l ∈ m.support, w ≤ wavelength l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ M →
    (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) →
    (∀ x ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) x‖ ≤ P₀) →
    (∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m.support,
      ell ^ i * ‖iteratedFDeriv ℝ (i + 1) (φ l) x‖ ≤ P₁ * Δ) →
    ∀ (Fstar : Nₘ → Eu (criticalDim n)) (e : OpenPartialHomeomorph Nₘ (Eu n)),
    ContMDiff 𝓘(ℝ, Eu n) 𝓘(ℝ, Eu (criticalDim n)) ∞ Fstar →
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eu n) ∞ Nₘ → Ω ⊆ e.target →
    let G := Fstar ∘ (e.symm : Eu n → Nₘ)
    ∀ (μ : ℝ) (H : Eu n → S ≃L[ℝ] StrongDual ℝ S)
      (B : Eu n → S →L[ℝ] Eu k)
      (frame : Eu n → Eu k →L[ℝ] Eu (criticalDim n)) (strength : Eu n → Eu k →L[ℝ] Eu k),
    μ ≠ 0 → (∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)) →
    (∀ x ∈ Z, ∀ v : Eu n, cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ G x v‖ ^ 2) →
    (∀ i ≤ N, ∀ x ∈ Z, ell ^ i * ‖iteratedFDeriv ℝ (i + 1) G x‖ ≤ G₀) →
    (∀ y ∈ Ω, ∀ s : S, s ≠ 0 → 0 < H y s s) → (∀ y ∈ Ω, Function.Surjective (B y)) →
    (∀ y ∈ Ω, ∀ v z : Eu n,
      B y (j.symm (symmetricSquareProduct (Eu n) v z)) =
        μ⁻¹ • ((frame y).comp (strength y)).adjoint
          ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection
            (fderiv ℝ (fderiv ℝ G) y v z))) →
    (∀ y ∈ Ω, ∀ q : Eu k, frame y (strength y q) ∈
      (LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ) →
    let row := fun i : Fin k => CriticalEmbedding.NewBatch09.normalizedNormalShapeRow μ G
      (fun y => frame y (strength y (EuclideanSpace.single i (1 : ℝ))))
    (∀ i, ContDiffOn ℝ ∞ (row i) Ω) →
    (∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z,
      (∑ i : Fin k, ell ^ d * ‖iteratedFDeriv ℝ d (row i) x‖) ≤ R₀ * Δ) →
    ContDiffOn ℝ ∞ frame Ω → ContDiffOn ℝ ∞ strength Ω →
    ∀ (i₀ : Eu n) (c : KernelAtlasChart B F i₀), Ω ⊆ c.domain →
    let ξ := fun y : Eu n => ∑ l ∈ m.support,
      ((m l : ℝ) * (w / wavelength l)) • fderiv ℝ (φ l) y
    let mixed := fun y : Eu n => normedMixedStressPencil j (B y) (ξ y)
    let pencil := fun y : Eu n => coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
    (∀ y ∈ Ω,
      Δ ≤ |Matrix.det (fun i l => pencil y (β l) (c.inclusion y (u i)))|) →
    (∀ x ∈ Z, ∀ i, ‖c.inclusion x (u i)‖ ≤ V) →
    (∀ x ∈ Z, ‖metricRowRightInverse (H x) (B x)‖ ≤ R_B) →
    (∀ i ≤ N, ∀ x ∈ Z,
      ell ^ i * ‖iteratedFDeriv ℝ i frame x‖ ≤ F₀ ∧ ell ^ i * ‖iteratedFDeriv ℝ i strength x‖ ≤ E₀) →
    ∀ K : Set (Eu n), IsCompact K → K ⊆ Ω →
    ∀ T : (Eu n → StrongDual ℝ S) × (Eu n → StrongDual ℝ S), ∀ u₀ : ℝ, 0 < u₀ →
    IntegerReturnInput Ω Z K ell N u₀ T →
    let gain := κ * (w / (ell * Δ))
    let sz := fun a : Fin (depth + 1) ↦ gain ^ a.val * u₀
    let rows := integerReturnRows j w G B mixed T
    let C := fun a : Fin (depth + 1) ↦ integerReturnCovectors B mixed (rows a.val)
    let carrier := fun y : Eu n ↦ ∏ l ∈ m.support,
      Complex.exp (Complex.I * ((φ l y / wavelength l : ℝ) : ℂ)) ^ (m l)
    let position := fun a : Fin (depth + 1) ↦
      let pq := integerCarrierEnvelopes j ξ H B frame strength G μ w (rows a.val)
      integerModulatedPositions carrier pq.1 pq.2
    let velocity := fun a : Fin (depth + 1) ↦ integerReturnRawVelocity μ w Δ 1 price price (sz a)
    let last := Fin.last depth
    Nonempty (PlacedIntegerMode Fstar e Ω Z K μ w (grade + 2) (∑ a, velocity a) (∑ a, velocity a)
      (integerReturnRawError w ell Δ price κ (sz last)) carrier (integerReturnPrincipal j T)
      (integerPacketLC Fstar e (C last).1 (C last).2)
      (∑ a, (position a).1) (∑ a, (position a).2)) := by
  classical
  obtain ⟨κ, price, hκ, hprice, buy⟩ := exists_combinedIntegerWord_of_geometry
    («ι» := Unit) (Nₘ := Nₘ) (k := k) j β u grade depth
    (M * P₀) (M * P₁) R₀ V R_B F₀ E₀ cG G₀
    (mul_nonneg hM hP₀) (mul_nonneg hM hP₁) hR₀ hV hR hF hE hcG hG₀
  refine ⟨κ, price, hκ, hprice, ?_⟩
  intro N ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m φ wavelength w hw hw₁ hwℓ hfast hm hφ hφ₀ hφ₁
    Fstar e hFstar he hΩe G μ H B frame strength hμ himm reserve hGj hH hs hshape hn row hrow hrowj
    hframe hstrength i₀ c hchart ξ mixed pencil det hframeval hright frameTable K compact hKΩ T u₀ hu₀
    initial gain sz rows C carrier position vel last
  let ψ : Eu n → ℝ := fun z ↦ ∑ l ∈ m.support, ((m l : ℝ) * (w / wavelength l)) * φ l z
  let m' : Unit →₀ ℤ := Finsupp.single () 1
  let φ' : Unit → Eu n → ℝ := fun _ ↦ ψ
  let wave' : Unit → ℝ := fun _ ↦ w
  have hsupp : m'.support = {()} := Finsupp.support_single () (one_ne_zero : (1 : ℤ) ≠ 0)
  have hm' : (∑ l ∈ m'.support, |(m' l : ℝ)|) ≤ 4 := by
    rw [hsupp, Finset.sum_singleton]
    have h1 : m' () = 1 := Finsupp.single_eq_same
    rw [h1]
    norm_num
  have hfast' : ∀ l ∈ m'.support, w ≤ wave' l := fun _ _ ↦ le_rfl
  have hφ' : ∀ l ∈ m'.support, ContDiffOn ℝ ∞ (φ' l) Ω :=
    fun _ _ ↦ collapsedPhase_contDiffOn m.support _ φ hφ
  have hφ₀' : ∀ x ∈ Z, ∀ l ∈ m'.support, ‖fderiv ℝ (φ' l) x‖ ≤ M * P₀ :=
    fun x hx _ _ ↦ collapsedPhase_fderiv_bound m φ wavelength openΩ hw hP₀ hfast hm hφ (sample hx) (hφ₀ x hx)
  have hφ₁' : ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ Z, ∀ l ∈ m'.support,
      ell ^ i * ‖iteratedFDeriv ℝ (i + 1) (φ' l) x‖ ≤ (M * P₁) * Δ :=
    fun i hi1 hiN x hx _ _ ↦ collapsedPhase_iteratedFDeriv_bound m φ wavelength openΩ hell.le hw hP₁ hΔ.le
      hfast hm hφ (sample hx) (hφ₁ i hi1 hiN x hx)
  let ξ' : Eu n → StrongDual ℝ (Eu n) := fun y ↦
    ∑ l ∈ m'.support, ((m' l : ℝ) * (w / wave' l)) • fderiv ℝ (φ' l) y
  have hξ : EqOn ξ' ξ Ω := by
    intro y hy
    dsimp only [ξ', φ', wave']
    rw [hsupp, Finset.sum_singleton]
    have h1 : m' () = 1 := Finsupp.single_eq_same
    rw [h1, Int.cast_one, div_self hw.ne', mul_one, one_smul]
    exact collapsedPhase_fderiv_eq m.support _ φ openΩ hφ hy
  let mixed' := fun y : Eu n ↦ normedMixedStressPencil j (B y) (ξ' y)
  let pencil' := fun y : Eu n ↦ coordinatePencilOperator j (ξ' y) (ContinuousLinearMap.id ℝ S)
  have hdet' : ∀ y ∈ Ω, Δ ≤ |Matrix.det (fun i l => pencil' y (β l) (c.inclusion y (u i)))| := by
    intro y hy
    have hpe : pencil' y = pencil y := by dsimp only [pencil', pencil]; rw [hξ hy]
    simpa only [hpe] using det y hy
  obtain ⟨Q⟩ := buy ell Δ hell hΔ hΔ₁ Ω Z openΩ sample m' φ' wave' w hw hw₁ hwℓ hfast' hm'
    hφ' hφ₀' hφ₁' Fstar e hFstar he hΩe μ H B frame strength hμ himm reserve hGj hH hs hshape hn
    hrow hrowj hframe hstrength i₀ c hchart hdet' hframeval hright frameTable K compact hKΩ T u₀ hu₀ initial
  let carrier' : Eu n → ℂ := fun y ↦ ∏ l ∈ m'.support,
    Complex.exp (Complex.I * ((φ' l y / wave' l : ℝ) : ℂ)) ^ (m' l)
  have hcarrier : EqOn carrier' carrier Ω := fun y _ ↦
    collapsedPhase_carrier_eq m φ wavelength hw y
  have hmixed : ∀ y ∈ Ω, mixed' y = mixed y := fun y hy ↦ by
    dsimp only [mixed', mixed]; rw [hξ hy]
  have hrows := integerReturnRows_eqOn j w G B (mixed₁ := mixed') (mixed₂ := mixed) T openΩ hmixed
  let rows' := integerReturnRows j w G B mixed' T
  let C' := fun a : Fin (depth + 1) ↦ integerReturnCovectors B mixed' (rows' a.val)
  have hC (a : Fin (depth + 1)) : EqOn (C' a).1 (C a).1 Ω ∧ EqOn (C' a).2 (C a).2 Ω :=
    integerReturnCovectors_eqOn B hmixed (hrows a.val).1 (hrows a.val).2
  have htrans (a d : Eu n) :
      EqOn (integerPacketLC Fstar e (C' last).1 (C' last).2 a d)
           (integerPacketLC Fstar e (C last).1 (C last).2 a d) Ω := by
    intro y hy
    have h1 := packetLeviCivitaForm_eqOn (G := Fstar ∘ (e.symm : Eu n → Nₘ)) openΩ (hC last).1 hy
    have h2 := packetLeviCivitaForm_eqOn (G := Fstar ∘ (e.symm : Eu n → Nₘ)) openΩ (hC last).2 hy
    simp only [integerPacketLC, h1, h2]
  let position' := fun a : Fin (depth + 1) ↦
    let pq := integerCarrierEnvelopes j ξ' H B frame strength G μ w (rows' a.val)
    integerModulatedPositions carrier' pq.1 pq.2
  have hpos (a : Fin (depth + 1)) :
      EqOn (position' a).1 (position a).1 Ω ∧ EqOn (position' a).2 (position a).2 Ω := by
    have henv := integerCarrierEnvelopes_eqOn j H B frame strength G μ w hξ
      (hrows a.val).1 (hrows a.val).2
    constructor <;> intro y hy
    · have h1 := henv.1 hy
      have h2 := henv.2 hy
      dsimp only [position', position, integerModulatedPositions, rows', rows]
      rw [hcarrier hy, h1, h2]
    · have h1 := henv.1 hy
      have h2 := henv.2 hy
      dsimp only [position', position, integerModulatedPositions, rows', rows]
      rw [hcarrier hy, h1, h2]
  have hUR : EqOn (∑ a, (position' a).1) (∑ a, (position a).1) Ω := fun y hy ↦ by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (hpos a).1 hy
  have hUI : EqOn (∑ a, (position' a).2) (∑ a, (position a).2) Ω := fun y hy ↦ by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ (hpos a).2 hy
  exact ⟨congrPlacedIntegerMode openΩ sample hcarrier htrans hUR hUI Q⟩

section SupplierAtMass
variable {κ «ι» J S F M : Type*} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype J] [DecidableEq J]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Word" => MixedIntegerWord κ «ι» S F n q

/-- Raw geometric inputs of a `MixedIntegerWord` with an arbitrary `l¹`-mass cap `massCap`.
Identical to `MixedIntegerWord.Raw` except `mass : (∑ l ∈ «D».label.support, |(«D».label l : ℝ)|) ≤ massCap`. -/
structure RawAtMass (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) («D» : Word) (e : OpenPartialHomeomorph M X) (Fᵣ : M → Y)
    (massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ) (N : ℕ) : Prop where
  determinant_le_one : «D».determinant ≤ 1
  openDomain : IsOpen «D».domain
  sample : «D».samples ⊆ «D».domain
  inChart : «D».domain ⊆ e.target
  compact : IsCompact «D».outerBody
  sampledBody : «D».outerBody ⊆ «D».samples
  seed_pos : 0 < «D».seed
  fastest : ∀ l ∈ «D».label.support, h ^ «D».exponent ≤ «D».wavelength l
  mass : (∑ l ∈ «D».label.support, |(«D».label l : ℝ)|) ≤ massCap
  phaseSmooth : ∀ l ∈ «D».label.support, ContDiffOn ℝ ∞ («D».phase l) «D».domain
  phaseValue : ∀ y ∈ «D».samples, ∀ l ∈ «D».label.support, ‖fderiv ℝ («D».phase l) y‖ ≤ P₀
  phaseJet : ∀ i, 1 ≤ i → i ≤ N → ∀ y ∈ «D».samples, ∀ l ∈ «D».label.support,
    (Real.sqrt (h ^ «D».exponent)) ^ i * ‖iteratedFDeriv ℝ (i + 1) («D».phase l) y‖ ≤ P₁ * «D».determinant
  immersion : ∀ y ∈ «D».domain, Function.Injective (fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y)
  reserve : ∀ y ∈ «D».samples, ∀ a : X, cG * ‖a‖ ^ 2 ≤ ‖fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y a‖ ^ 2
  position : ∀ i ≤ N, ∀ y ∈ «D».samples, (Real.sqrt (h ^ «D».exponent)) ^ i *
    ‖iteratedFDeriv ℝ (i + 1) (Fᵣ ∘ (e.symm : X → M)) y‖ ≤ G₀
  positive : ∀ y ∈ «D».domain, ∀ v : S, v ≠ 0 → 0 < «D».H y v v
  surj : ∀ y ∈ «D».domain, Function.Surjective («D».B y)
  shape : ∀ y ∈ «D».domain, ∀ a b : X, «D».B y (j.symm (symmetricSquareProduct X a b)) =
    let G := Fᵣ ∘ (e.symm : X → M)
    μ⁻¹ • ((«D».frame y).comp («D».strength y)).adjoint
      ((LinearMap.range (fderiv ℝ G y).toLinearMap)ᗮ.starProjection (fderiv ℝ (fderiv ℝ G) y a b))
  normal : ∀ y ∈ «D».domain, ∀ a, «D».frame y («D».strength y a) ∈
    (LinearMap.range (fderiv ℝ (Fᵣ ∘ (e.symm : X → M)) y).toLinearMap)ᗮ
  rowSmooth : ∀ i : Fin q, ContDiffOn ℝ ∞ (NewBatch09.normalizedNormalShapeRow μ (Fᵣ ∘ (e.symm : X → M))
    (fun y ↦ «D».frame y («D».strength y (EuclideanSpace.single i 1)))) «D».domain
  rowJet : ∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ «D».samples, (∑ i : Fin q, (Real.sqrt (h ^ «D».exponent)) ^ d *
    ‖iteratedFDeriv ℝ d (NewBatch09.normalizedNormalShapeRow μ (Fᵣ ∘ (e.symm : X → M))
      (fun y ↦ «D».frame y («D».strength y (EuclideanSpace.single i (1 : ℝ))))) x‖) ≤ R₀ * «D».determinant
  frameSmooth : ContDiffOn ℝ ∞ «D».frame «D».domain
  strengthSmooth : ContDiffOn ℝ ∞ «D».strength «D».domain
  inKernel : «D».domain ⊆ «D».kernel.domain
  det : ∀ y ∈ «D».domain, «D».determinant ≤ |Matrix.det (fun i l ↦
    coordinatePencilOperator j («D».xi (h ^ «D».exponent) y) (ContinuousLinearMap.id ℝ S)
      (β l) («D».kernel.inclusion y (basis i)))|
  kernelValue : ∀ x ∈ «D».samples, ∀ i, ‖«D».kernel.inclusion x (basis i)‖ ≤ V
  inverseValue : ∀ x ∈ «D».samples, ‖metricRowRightInverse («D».H x) («D».B x)‖ ≤ R_B
  frameJet : ∀ i ≤ N, ∀ x ∈ «D».samples, (Real.sqrt (h ^ «D».exponent)) ^ i * ‖iteratedFDeriv ℝ i «D».frame x‖ ≤ F₀ ∧
    (Real.sqrt (h ^ «D».exponent)) ^ i * ‖iteratedFDeriv ℝ i «D».strength x‖ ≤ E₀
  input : IntegerReturnInput «D».domain «D».samples «D».outerBody (Real.sqrt (h ^ «D».exponent)) N «D».seed «D».forcing

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem RawAtMass.ofRaw {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {«D» : Word} {e : OpenPartialHomeomorph M X} {Fᵣ : M → Y}
    {massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ} (h4 : 4 ≤ massCap)
    (raw : «D».Raw j β basis e Fᵣ μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ N) :
    RawAtMass j β basis «D» e Fᵣ massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ N :=
  ⟨raw.determinant_le_one, raw.openDomain, raw.sample, raw.inChart, raw.compact, raw.sampledBody,
   raw.seed_pos, raw.fastest, raw.mass.trans h4, raw.phaseSmooth, raw.phaseValue, raw.phaseJet,
   raw.immersion, raw.reserve, raw.position, raw.positive, raw.surj, raw.shape, raw.normal,
   raw.rowSmooth, raw.rowJet, raw.frameSmooth, raw.strengthSmooth, raw.inKernel, raw.det,
   raw.kernelValue, raw.inverseValue, raw.frameJet, raw.input⟩

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
theorem RawAtMass.toRaw {j : S ≃ₗ[ℝ] SymmetricSquare X} {β : Module.Basis J ℝ (StrongDual ℝ X)}
    {basis : Module.Basis J ℝ F} {«D» : Word} {e : OpenPartialHomeomorph M X} {Fᵣ : M → Y}
    {massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ} {N : ℕ} (h4 : massCap ≤ 4)
    (raw : RawAtMass j β basis «D» e Fᵣ massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ N) :
    «D».Raw j β basis e Fᵣ μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ N :=
  ⟨raw.determinant_le_one, raw.openDomain, raw.sample, raw.inChart, raw.compact, raw.sampledBody,
   raw.seed_pos, raw.fastest, raw.mass.trans h4, raw.phaseSmooth, raw.phaseValue, raw.phaseJet,
   raw.immersion, raw.reserve, raw.position, raw.positive, raw.surj, raw.shape, raw.normal,
   raw.rowSmooth, raw.rowJet, raw.frameSmooth, raw.strengthSmooth, raw.inKernel, raw.det,
   raw.kernelValue, raw.inverseValue, raw.frameJet, raw.input⟩

abbrev wordsAtMass (R : MixedInverseRates) (massCap : ℝ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) («D» : Word) (e : OpenPartialHomeomorph M X)
    (G : M → Y) (μ h : ℝ) (N : ℕ) : Prop :=
  RawAtMass j β basis «D» e G massCap μ h R.phase R.phaseJet R.shapeJet R.kernel
    R.rightInverse R.frame R.strength R.immersion R.position N

/-- Uniform word supplier at arbitrary `l¹`-mass cap `massCap ≥ 0`.
Returns constants `C ≥ 1, K ≥ 0` independent of `h`, charts, labels, and sources,
supplying the exact canonical `«D».sourcePlaced j e G m L μ h C K`. -/
theorem exists_mixedWord_supplier_at_mass [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (m L : ℕ) (massCap P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ)
    (hmass : 0 ≤ massCap) (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀) (hV : 0 ≤ V) (hR : 0 ≤ R_B)
    (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X),
      e ∈ maximalAtlas IM ∞ M → ∀ (G : M → Y), ContMDiff IM IY ∞ G →
      ∀ (μ h : ℝ), μ ≠ 0 → 0 < h → 0 < «D».determinant → h ^ «D».exponent ≤ 1 →
      RawAtMass j β basis «D» e G massCap μ h P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ (m + 3 + L) →
      «D».sourcePlaced j e G m L μ h C K := by
  obtain ⟨C, K, hC, hK, buy⟩ := exists_combinedIntegerWord_of_geometry_at_mass
    («ι» := κ) (Nₘ := M) (k := q) j β basis m L massCap P₀ P₁ R₀ V R_B F₀ E₀ cG G₀
    hmass hP₀ hP₁ hR₀ hV hR hF hE hcG hG₀
  refine ⟨C, K, hC, hK, ?_⟩
  intro «D» e he G smooth μ h hμ hh hd w1 raw
  have bodySub := mixedWordBody_subset «D».forcing raw.compact.isClosed raw.input.2.2.1
  have comp : IsCompact «D».body := raw.compact.of_isClosed_subset isClosed_closure bodySub
  have inside := bodySub.trans (raw.sampledBody.trans raw.sample)
  have hnew : IntegerReturnInput «D».domain «D».samples «D».body (Real.sqrt (h ^ «D».exponent))
      (m + 3 + L) «D».seed «D».forcing :=
    ⟨raw.input.1, raw.input.2.1, fun y hy out ↦ mixedWordBody_exterior «D».forcing hy out, raw.input.2.2.2⟩
  have hw := Real.rpow_pos_of_pos hh «D».exponent
  have small : h ^ «D».exponent ≤ Real.sqrt (h ^ «D».exponent) := by
    have sq := Real.sq_sqrt hw.le
    nlinarith [Real.sqrt_nonneg (h ^ «D».exponent), mul_nonneg hw.le (sub_nonneg.mpr w1)]
  exact buy (Real.sqrt (h ^ «D».exponent)) «D».determinant (Real.sqrt_pos.2 hw) hd raw.determinant_le_one
    «D».domain «D».samples raw.openDomain raw.sample «D».label «D».phase «D».wavelength (h ^ «D».exponent)
    hw w1 small raw.fastest raw.mass raw.phaseSmooth raw.phaseValue raw.phaseJet G e smooth he raw.inChart μ
    «D».H «D».B «D».frame «D».strength hμ raw.immersion raw.reserve raw.position raw.positive raw.surj raw.shape
    raw.normal raw.rowSmooth raw.rowJet raw.frameSmooth raw.strengthSmooth «D».center «D».kernel raw.inKernel
    raw.det raw.kernelValue raw.inverseValue raw.frameJet «D».body comp inside «D».forcing «D».seed
    raw.seed_pos hnew

/-- Preselected unit inverse fees at arbitrary `l¹`-mass cap `massCap ≥ 0`. -/
def highMassUnitFees [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (R : MixedInverseRates) (massCap : ℝ) (hmass : 0 ≤ massCap)
    (m L : ℕ) : ℝ × ℝ :=
  let buy := exists_mixedWord_supplier_at_mass (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis m L massCap R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength
    R.immersion R.position hmass R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2
    R.frame.2 R.strength.2 R.immersion.2 R.position.2
  (buy.choose, buy.choose_spec.choose)

theorem highMassUnitFees_spec [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (R : MixedInverseRates) (massCap : ℝ) (hmass : 0 ≤ massCap)
    (m L : ℕ) :
    let P := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis R massCap hmass m L
    1 ≤ P.1 ∧ 0 ≤ P.2 ∧ ∀ («D» : Word) (e : OpenPartialHomeomorph M X),
      e ∈ maximalAtlas IM ∞ M → ∀ (G : M → Y), ContMDiff IM IY ∞ G →
      ∀ μ h, μ ≠ 0 → 0 < h → 0 < «D».determinant → h ^ «D».exponent ≤ 1 →
      wordsAtMass R massCap j β basis «D» e G μ h (m + 3 + L) →
      «D».sourcePlaced j e G m L μ h P.1 P.2 := by
  let buy := exists_mixedWord_supplier_at_mass (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis m L massCap R.phase R.phaseJet R.shapeJet R.kernel R.rightInverse R.frame R.strength
    R.immersion R.position hmass R.phase.2 R.phaseJet.2 R.shapeJet.2 R.kernel.2 R.rightInverse.2
    R.frame.2 R.strength.2 R.immersion.2 R.position.2
  exact buy.choose_spec.choose_spec

/-- Chain movement and comparison prices for a degree-`d₀` carrier stage at mass cap `2 * d₀`. -/
def carrierChainPrices [Fintype «ι»] [T2Space M]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F) (L : MixedPhysicalSite κ «ι» n M) (R : MixedInverseRates)
    (c : MixedStageRates) (m depth d₀ : ℕ) (primaryRate : ℝ) : ℝ × ℝ :=
  let f := highMassUnitFees (κ := κ) («ι» := «ι») (q := q) (M := M)
    j β basis R ((2 * d₀ : ℕ) : ℝ) (Nat.cast_nonneg _) m depth
  let B := (c.cut : ℝ) * (1 + 2 * primaryRate) ^ (2 * d₀) * c.seed
  (c.meanMovement + mixedMovementPrice (L.transition m) c.determinant f.2 m depth * B,
   c.meanError + mixedLastPrice (L.transition m) f.1 c.determinant f.2 m depth * B)

end SupplierAtMass
end ArbitraryMassInverse

end NeonHighDegreeCarrier
end CriticalEmbedding.Convergence
end
