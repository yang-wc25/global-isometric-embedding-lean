import CriticalEmbedding.Installation.NativeTangentialLeakageJets

/-! All spatial derivatives of the old tangential leakage at the actual
circle update, priced before either width or the slope is chosen. -/
noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeTangentialLeakageJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeCircleLeakage

namespace CriticalEmbedding.Installation.NativeCircleTiltJets
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The unit displacement in the jet theorem produces exactly the same
circle at the original amplitude and the same updated projection. -/
theorem circle_leakage_apply (F : D → V) (a θ : D → ℝ) (e p : D → V) (c : D)
    (s : {t : ℝ // 0<t}) (L : ℝ) (x v w : D) :
    leakage F (circlePosition a θ e p 1) c s L x v w =
      L⁻¹ • (firstJetNormal (fderiv ℝ (nativePosition F c s + circlePosition a θ e p (L*(s:ℝ))) x)).starProjection
        (oldTangential F (c+(s:ℝ) • x) v w) := by
  have z : (L*(s:ℝ)) • circlePosition a θ e p 1 = circlePosition a θ e p (L*(s:ℝ)) := by
    funext y
    simp only [Pi.smul_apply,circlePosition,smul_smul]
    congr 1
    ring
  rw [leakage_apply,z]

private theorem physical_field {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : ℕ) (c : D) (s r : {t : ℝ // 0<t}) (hsr : (s:ℝ)≤r) (O Ω : Set D)
    (maps : ∀ y ∈ O, c+(s:ℝ) • y ∈ Ω) (f : D → G) (hf : ContDiffOn ℝ ∞ f Ω) (R : ℝ)
    (bf : WeightedJetBound J r ((fun y : D => c+(s:ℝ) • y) '' O) f R) :
    JetBudget J nativeScale O O (fun y => f (c+(s:ℝ) • y)) R := by
  have hp : ContDiff ℝ ∞ (fun y : D => c+(s:ℝ) • y) := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  refine ⟨(hf.comp hp.contDiffOn maps).of_le (by simp),bf.1,?_⟩
  intro j hj y hy
  have h := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at h
  rw [h,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  simp only [one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans
    (bf.2 j hj _ ⟨y,hy,rfl⟩)

/-- The finite jet price and permissible slope-width product are selected
from material measurements. There is no first-derivative budget for the
completed circle displacement among the assumptions. -/
theorem exists_physical_circle_leakage_jets (J : ℕ) (φ : D → ℝ) {S Ω : Set D} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsΩ : S ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (b R : ℝ) (hb : 0<b) (hR : 0≤R) :
    ∃ K > 0, ∃ δ > 0, ∀ (L : ℝ), 0<L → ∀ (c : D) (s r : {t : ℝ // 0<t}),
    (s:ℝ)≤1 → (s:ℝ)≤r → L*(s:ℝ)≤δ → ∀ (O : Set D), IsOpen O →
    ∀ (F : D → V) (a : D → ℝ) (e p : D → V),
    let point := fun y : D => c+(s:ℝ) • y
    (∀ y ∈ O, point y ∈ S) → ContDiffOn ℝ ∞ F Ω → ContDiffOn ℝ ∞ a Ω →
    ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω → (∀ y ∈ O, ∀ v, b*‖v‖ ≤ ‖fderiv ℝ F (point y) v‖) →
    (∀ j ≤ J+1, ∀ y ∈ O, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) F (point y)‖ ≤ R) →
    WeightedJetBound (J+1) r (point '' O) a R → WeightedJetBound (J+1) r (point '' O) e R →
    WeightedJetBound (J+1) r (point '' O) p R →
    let Z := circlePosition (a ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point) 1
    JetBudget J nativeScale O O (leakage F Z c s L) (K*((s:ℝ)/r)) := by
  have ht : (2*Real.pi) ≠ 0 := by positivity
  obtain ⟨U,hU,hcos⟩ := exists_native_periodic_profile_jet_bound φ hS hΩ hsΩ hφ
    Real.cos Real.contDiff_cos ht Real.cos_periodic (J+1)
  obtain ⟨W,hW,hsin⟩ := exists_native_periodic_profile_jet_bound φ hS hΩ hsΩ hφ
    Real.sin Real.contDiff_sin ht Real.sin_periodic (J+1)
  let B := (2:ℝ)^(J+1)
  let M := R+B*R*(B*U*R+B*W*R)
  have hB : 0 ≤ B := by positivity
  have hRM : R ≤ M := by exact le_add_of_nonneg_right (by positivity)
  have hM := hR.trans hRM
  obtain ⟨K,hK,price⟩ := exists_physical_leakage_jets (n:=n) (N:=N) J b M hb hM
  let δ := min 1 ((b/2)/(M+1))
  have hd : 0<δ := lt_min zero_lt_one (div_pos (half_pos hb) (by linarith))
  refine ⟨K,hK,δ,hd,?_⟩
  intro L hL c s r hs hsr hμ O hO F a e p point hw hF ha he hp hl hf ba be bp Z
  have hwΩ : Set.MapsTo point O Ω := fun y hy => hsΩ (hw y hy)
  have hpt : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hθ : ContDiffOn ℝ ∞ (nativePhase φ c s) O := (hφ.comp hpt.contDiffOn hwΩ).const_smul ((s:ℝ)⁻¹)
  have hc : JetBudget (J+1) nativeScale O O (fun y => Real.cos (nativePhase φ c s y)) U := by
    refine ⟨hθ.cos.of_le (by simp),hU.le,?_⟩
    intro j hj y hy
    simpa only [zero_add,one_pow,one_mul] using hcos 0 c s hs y (hw _ hy) j hj
  have hi : JetBudget (J+1) nativeScale O O (fun y => Real.sin (nativePhase φ c s y)) W := by
    refine ⟨hθ.sin.of_le (by simp),hW.le,?_⟩
    intro j hj y hy
    simpa only [zero_add,one_pow,one_mul] using hsin 0 c s hs y (hw _ hy) j hj
  have br := JetBudget.add hO Set.Subset.rfl
    (JetBudget.smul hO Set.Subset.rfl hc (physical_field _ c s r hsr O Ω hwΩ e he R be))
    (JetBudget.smul hO Set.Subset.rfl hi (physical_field _ c s r hsr O Ω hwΩ p hp R bp))
  have z := JetBudget.const_smul hO Set.Subset.rfl (-1:ℝ) (JetBudget.smul hO Set.Subset.rfl
    (physical_field _ c s r hsr O Ω hwΩ a ha R ba) br)
  let g := fun y => a (point y) • (Real.cos (nativePhase φ c s y) • e (point y) + Real.sin (nativePhase φ c s y) • p (point y))
  have hzg : Z = (-1:ℝ) • g := by funext y; simp [Z,g,circlePosition,Reference.primitiveCircle,smul_smul]
  have hZ : ContDiffOn ℝ ∞ Z O := by
    rw [hzg]
    exact ((ha.comp hpt.contDiffOn hwΩ).smul ((hθ.cos.smul (he.comp hpt.contDiffOn hwΩ)).add
      (hθ.sin.smul (hp.comp hpt.contDiffOn hwΩ)))).const_smul (-1:ℝ)
  have bZ : WeightedJetBound (J+1) nativeScale O Z M := by
    rw [hzg]
    apply (z.le _).2
    dsimp only [B,M]
    rw [abs_neg,abs_one,one_mul]
    linarith
  have small : L*(s:ℝ)*M ≤ b/2 := by
    have h := (le_div_iff₀ (show 0<M+1 by linarith)).mp (hμ.trans (min_le_right 1 _))
    nlinarith [mul_nonneg hL.le s.property.le]
  exact price L hL c s r hsr (hμ.trans (min_le_left _ _)) small O Ω hO hΩ F Z hF hZ hwΩ hl
    (fun j hj y hy => (hf j hj y hy).trans hRM) bZ

end CriticalEmbedding.Installation.NativeCircleTiltJets
