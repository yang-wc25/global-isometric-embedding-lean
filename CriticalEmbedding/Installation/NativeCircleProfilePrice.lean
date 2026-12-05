import CriticalEmbedding.Installation.NativeShapeJetIdentity
import Smoothing.WeightedActualProjection

/-! Separate finite jet price of the true unit circle position and
the corresponding new normal projection. -/
noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.NativeTangentialLeakageJets CriticalEmbedding.Installation.NativeCircleStage
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeCircleLeakage

namespace CriticalEmbedding.Installation.NativeCircleProfilePrice
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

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

/-- The unit oscillation is priced on the physical compact phase block
before the native center, width and the three physical fields. -/
theorem exists_unit_circle_jets (G : ℕ) (φ : D → ℝ) {S Ω : Set D} (hS : IsCompact S)
    (hΩ : IsOpen Ω) (hsΩ : S ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (R : ℝ) (hR : 0≤R) :
    ∃ K > 0, ∀ (c : D) (s r : {t : ℝ // 0<t}), (s:ℝ)≤1 → (s:ℝ)≤r → ∀ (O : Set D), IsOpen O →
    ∀ (a : D → ℝ) (e p : D → V), let point := fun y : D => c+(s:ℝ) • y
    (∀ y ∈ O, point y ∈ S) → ContDiffOn ℝ ∞ a Ω → ContDiffOn ℝ ∞ e Ω → ContDiffOn ℝ ∞ p Ω →
    WeightedJetBound G r (point '' O) a R → WeightedJetBound G r (point '' O) e R →
    WeightedJetBound G r (point '' O) p R →
    let Z := circlePosition (a ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point) 1
    ContDiffOn ℝ ∞ Z O ∧ WeightedJetBound G nativeScale O Z K := by
  have ht : (2*Real.pi) ≠ 0 := by positivity
  obtain ⟨U,hU,hcos⟩ := exists_native_periodic_profile_jet_bound φ hS hΩ hsΩ hφ
    Real.cos Real.contDiff_cos ht Real.cos_periodic G
  obtain ⟨W,hW,hsin⟩ := exists_native_periodic_profile_jet_bound φ hS hΩ hsΩ hφ
    Real.sin Real.contDiff_sin ht Real.sin_periodic G
  let B := (2:ℝ)^G
  let K := B*R*(B*U*R+B*W*R)+1
  have hB : 0 < B := by positivity
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro c s r hs hsr O hO a e p point hw ha he hp ba be bp Z
  have hwΩ : Set.MapsTo point O Ω := fun y hy => hsΩ (hw y hy)
  have hpt : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s:ℝ))
  have hθ : ContDiffOn ℝ ∞ (nativePhase φ c s) O := (hφ.comp hpt.contDiffOn hwΩ).const_smul ((s:ℝ)⁻¹)
  have hc : JetBudget G nativeScale O O (fun y => Real.cos (nativePhase φ c s y)) U := by
    refine ⟨hθ.cos.of_le (by simp),hU.le,?_⟩
    intro j hj y hy
    simpa only [zero_add,one_pow,one_mul] using hcos 0 c s hs y (hw _ hy) j hj
  have hi : JetBudget G nativeScale O O (fun y => Real.sin (nativePhase φ c s y)) W := by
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
  refine ⟨hZ,?_⟩
  rw [hzg]
  apply (z.le _).2
  dsimp only [K,B]
  rw [abs_neg,abs_one,one_mul]
  linarith

open GlobalEmbedding.Continuation

/-- An actual new projector uses only the old full-rank reserve and
actual old/increment jet budgets. -/
theorem exists_new_normal_jets (J : ℕ) (b M : ℝ) (hb : 0<b) (hM : 0≤M) :
    ∃ K > 0, ∀ (μ : ℝ), 0≤μ → μ≤1 → μ*M≤b/2 → ∀ (O : Set D), IsOpen O →
    ∀ (A W : D → D →L[ℝ] V), ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ W O →
    (∀ x ∈ O, ∀ v, b*‖v‖ ≤ ‖A x v‖) → WeightedJetBound J nativeScale O A M →
    WeightedJetBound J nativeScale O W M →
    JetBudget J nativeScale O O (fun x => (firstJetNormal (A x+μ • W x)).starProjection) K := by
  let T := M+M
  let c := (b/2)^2
  have hc : 0<c := sq_pos_of_pos (half_pos hb)
  have hT : 0≤T := add_nonneg hM hM
  let H := slowInverseMajorant c⁻¹ (2^J*T^2) J
  have hH : 0≤H := slowInverseMajorant_nonneg (inv_nonneg.mpr hc.le) (by positivity) J
  let K := 1+2^J*(2^J*T*H)*T
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro μ hμ h1 hsmall O hO A W hA hW hl ba bw
  let F := A+μ • W
  have hF : ContDiffOn ℝ ∞ F O := hA.add (hW.const_smul μ)
  have bu := JetBudget.const_smul hO Set.Subset.rfl μ (show JetBudget J nativeScale O O W M from ⟨hW.of_le (by simp),bw⟩)
  have ba' : JetBudget J nativeScale O O A M := ⟨hA.of_le (by simp),ba⟩
  have bF : JetBudget J nativeScale O O F T := (JetBudget.add hO Set.Subset.rfl ba' bu).le (by
    rw [abs_of_nonneg hμ]
    exact add_le_add le_rfl (mul_le_of_le_one_left hM h1))
  have low x (hx : x∈O) (v : D) : c*‖v‖^2 ≤ ‖F x v‖^2 := by
    have hz : ‖W x‖ ≤ M := by simpa only [one_pow,one_mul,norm_iteratedFDeriv_zero] using bw.2 0 (Nat.zero_le _) x hx
    have hh := perturbed_frame_lower (A x) (W x) b μ hμ (hl x hx) ((mul_le_mul_of_nonneg_left hz hμ).trans hsmall) v
    change (b/2)^2*‖v‖^2 ≤ _
    rw [←mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (half_pos hb).le (norm_nonneg _)) hh _
  obtain ⟨hN,bN⟩ := actual_normal_projection_slow_jets F O hO hF J 1 c T zero_lt_one hc hT low bF.2.2
  exact ⟨hN.of_le (by simp),hK.le,bN⟩

end CriticalEmbedding.Installation.NativeCircleProfilePrice
