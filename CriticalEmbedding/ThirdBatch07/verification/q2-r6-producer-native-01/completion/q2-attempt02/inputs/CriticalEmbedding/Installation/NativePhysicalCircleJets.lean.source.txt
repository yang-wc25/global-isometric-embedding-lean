import CriticalEmbedding.Installation.NativeCircleTensor

/-! # The finite-grade circle estimate on physical windows

A fixed material potential on a compact block selects the common derivative
ceilings for both periodic profiles before any chart center, stage amplitude
or width. The old physical amplitude and frame columns enter only through
their previous-width jets.
-/

noncomputable section
open Filter
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeCircleRowJets
open CriticalEmbedding.Installation.NativeCircleTensor CriticalEmbedding.Installation.NormalStrain

namespace CriticalEmbedding.Installation.NativePhysicalCircleJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

private theorem native_fields {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (c : D) (s r : {b : ℝ // 0 < b}) (hs : (s:ℝ) ≤ r)
    (S : Set D) (f : D → G) (R M : ℝ) (hRM : R ≤ M)
    (bf : WeightedJetBound (J+1) r ((fun y : D => c+(s:ℝ) • y) '' S) f R) :
    let fₙ := fun y : D => f (c+(s:ℝ) • y)
    WeightedJetBound J nativeScale S fₙ M ∧ positiveJets J S fₙ ((s:ℝ)/r*M) := by
  intro fₙ
  constructor
  · refine ⟨bf.1.trans hRM,?_⟩
    intro j hj y hy
    have hd := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
      (inv_ne_zero s.property.ne') j y
    simp only [inv_inv] at hd
    have hp := bf.2 j (by omega) _ ⟨y,hy,rfl⟩
    change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun q => f (c+(s:ℝ) • q)) y‖ ≤ M
    rw [one_pow, one_mul,hd,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hs j) (norm_nonneg _)).trans hp).trans hRM
  · exact previous_width_positiveJets J S f c s r hs M (bf.1.trans hRM)
      (fun j hj y hy => (bf.2 (j+1) (by omega) _ ⟨y,hy,rfl⟩).trans hRM)

/-- Physical, positive previous/current widths. The priced tensor uses the
original profile and the actual potential with its unrestricted value at the
chart center. No inverse of the material covector appears. -/
theorem exists_uniform_physical_circle_jet_bound (J : ℕ) (φ : D → ℝ) {K Ω : Set D}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (μ old : ℝ), 0 ≤ old → ∀ (c : D) (s r : {b : ℝ // 0 < b}),
    (s:ℝ) ≤ 1 → (s:ℝ) ≤ r → ∀ (O S : Set D), IsOpen O → S ⊆ O →
    ∀ (P : D → V) (a : D → ℝ) (e p : D → V),
    let point := fun y : D => c+(s:ℝ) • y
    let θ := nativePhase φ c s
    let aₙ := a ∘ point
    let eₙ := e ∘ point
    let pₙ := p ∘ point
    (∀ x ∈ O, point x ∈ K) → ContDiffOn ℝ (J+2 : ℕ) P O →
    ContDiffOn ℝ (J+1 : ℕ) a Ω → ContDiffOn ℝ (J+1 : ℕ) e Ω → ContDiffOn ℝ (J+1 : ℕ) p Ω →
    WeightedJetBound (J+1) r (point '' S) a R →
    WeightedJetBound (J+1) r (point '' S) e R → WeightedJetBound (J+1) r (point '' S) p R →
    (∀ x ∈ O, eₙ x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ ∧
      pₙ x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) →
    (∀ x ∈ O, inner ℝ (eₙ x) (eₙ x) = 1 ∧ inner ℝ (pₙ x) (pₙ x) = 1 ∧ inner ℝ (eₙ x) (pₙ x) = 0) →
    (∀ v w : D, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      WeightedJetBound J nativeScale S (pairedRow P eₙ v w) (|μ| * old) ∧
      WeightedJetBound J nativeScale S (pairedRow P pₙ v w) (|μ| * old)) →
    ContDiffOn ℝ J (metricError P aₙ θ eₙ pₙ μ) O ∧
      WeightedJetBound J nativeScale S (metricError P aₙ θ eₙ pₙ μ) (μ^2*C*(old+(s:ℝ)/r)) := by
  obtain ⟨T,hT,hpos⟩ := exists_nativePhase_positive_jet_ceiling φ hK hΩ hKΩ hφ (J+1)
  have ht : (2*Real.pi) ≠ 0 := by positivity
  obtain ⟨U,hU,hco⟩ := exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ
    Real.cos Real.contDiff_cos ht Real.cos_periodic J
  obtain ⟨W,hW,hsi⟩ := exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ
    Real.sin Real.contDiff_sin ht Real.sin_periodic J
  let M := R+U+W+T^(J+1)
  have hT0 : 0 ≤ T := le_trans zero_le_one hT
  have hTp : 0 ≤ T^(J+1) := pow_nonneg hT0 _
  have hRM : R ≤ M := by dsimp only [M]; linarith
  have hUM : U ≤ M := by dsimp only [M]; linarith
  have hWM : W ≤ M := by dsimp only [M]; linarith
  have hTM : T^(J+1) ≤ M := by dsimp only [M]; linarith
  obtain ⟨C,hC,charge⟩ := exists_uniform_metricError_jet_bound (n:=n) (N:=N) J M (hR.trans hRM)
  refine ⟨C,hC,?_⟩
  intro μ old ho c s r hs hsr O S hO hSO P a e p point θ aₙ eₙ pₙ hwin hP ha he hp ba be bp hn hf br
  have hwhere : Set.MapsTo point O Ω := fun _ hx => hKΩ (hwin _ hx)
  have hpoint : ContDiff ℝ ∞ point := by
    change ContDiff ℝ ∞ (fun y : D => c+(s:ℝ) • y)
    exact contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hpt : ContDiffOn ℝ (J+1 : ℕ) point O := (hpoint.of_le (by simp)).contDiffOn
  have hθ : ContDiffOn ℝ (J+1 : ℕ) θ O := ((hφ.of_le (by simp)).comp hpt hwhere).const_smul ((s:ℝ)⁻¹)
  have af := native_fields J c s r hsr S a R M hRM ba
  have ef := native_fields J c s r hsr S e R M hRM be
  have pf := native_fields J c s r hsr S p R M hRM bp
  have bc : WeightedJetBound J nativeScale S (fun y => Real.cos (θ y)) M := by
    refine ⟨hR.trans hRM,?_⟩
    intro j hj x hx
    simpa only [zero_add,one_pow,one_mul,θ] using (hco 0 c s hs x (hwin _ (hSO hx)) j hj).trans hUM
  have bs : WeightedJetBound J nativeScale S (fun y => Real.sin (θ y)) M := by
    refine ⟨hR.trans hRM,?_⟩
    intro j hj x hx
    simpa only [zero_add,one_pow,one_mul,θ] using (hsi 0 c s hs x (hwin _ (hSO hx)) j hj).trans hWM
  have dt : positiveJets J S θ M := by
    refine ⟨hR.trans hRM,?_⟩
    intro j hj x hx
    exact (hpos c s hs x (hwin _ (hSO hx)) (j+1) (by omega) (by omega)).trans
      ((pow_le_pow_right₀ hT (by omega : j+1 ≤ J+1)).trans hTM)
  exact charge μ ((s:ℝ)/r) old (div_nonneg s.property.le r.property.le)
    ((div_le_one r.property).2 hsr) ho O S hO hSO P aₙ θ eₙ pₙ hP (ha.comp hpt hwhere) hθ
    (he.comp hpt hwhere) (hp.comp hpt hwhere) hn hf af.1 ef.1 pf.1 bc bs af.2 ef.2 pf.2 dt br

/-- Evaluation of the bundled physical tensor buys the original material
covector square even at a stationary point of the material potential. -/
theorem physical_metricError_apply (P : D → V) (a φ : D → ℝ) (e p : D → V)
    (c : D) (s : {b : ℝ // 0 < b}) (μ : ℝ) (x v w : D)
    (hφ : DifferentiableAt ℝ φ (c+(s:ℝ) • x)) :
    let point := fun y : D => c+(s:ℝ) • y
    let z := point x
    let aₙ := a ∘ point
    let eₙ := e ∘ point
    let pₙ := p ∘ point
    let θ := nativePhase φ c s
    metricError P aₙ θ eₙ pₙ μ x v w =
      coordinateGram (P+circlePosition aₙ θ eₙ pₙ μ) x v w - coordinateGram P x v w -
        μ^2*(a z)^2*fderiv ℝ φ z v*fderiv ℝ φ z w := by
  intro point z aₙ eₙ pₙ θ
  rw [metricError_apply, purchasedError, show fderiv ℝ θ x = _ from fderiv_nativePhase φ c s x hφ]
  rfl

end CriticalEmbedding.Installation.NativePhysicalCircleJets
