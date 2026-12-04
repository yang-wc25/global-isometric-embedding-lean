import CriticalEmbedding.Installation.NativeRadialTensorJets

/-! All grades of the actual radial acceleration charged at the two
material widths. The angle, the amplitude and both normal columns are
pulled back from the indicated physical fields. -/

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.NativeRadialTensorJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.Installation.NativePhysicalRadialJets

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)

/-- The measured previous-width jet of an actual physical field bounds
its native value and every positive derivative of its pullback. -/
theorem prior_field (J : ℕ) (c : D) (s r : {t : ℝ // 0<t}) (hs : (s:ℝ) ≤ r)
    (S : Set D) (E : D → V) (T : ℝ)
    (hE : WeightedJetBound (J+2) r ((fun y : D => c+(s:ℝ) • y) '' S) E T) :
    let e := fun y : D => E (c+(s:ℝ) • y)
    WeightedJetBound J nativeScale S e T ∧ positiveJets (J+1) S e ((s:ℝ)/r*T) := by
  intro e
  constructor
  · refine ⟨hE.1,?_⟩
    intro j hj y hy
    have hd := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling E c
      (inv_ne_zero s.property.ne') j y
    simp only [inv_inv] at hd
    change (1:ℝ)^j*‖iteratedFDeriv ℝ j (fun q => E (c+(s:ℝ) • q)) y‖ ≤ T
    rw [one_pow,one_mul,hd,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hs j) (norm_nonneg _)).trans
      (hE.2 j (by omega) _ ⟨y,hy,rfl⟩)
  · exact previous_width_positiveJets (J+1) S E c s r hs T hE.1
      (fun j hj y hy => hE.2 (j+1) (by omega) _ ⟨y,hy,rfl⟩)

/-- One factor of s/r is retained by every native phase derivative at
orders two through J+2. The first derivative is bounded with no ratio. -/
theorem physical_phase_cost (J : ℕ) (φ : D → ℝ) (c : D) (s r : {t : ℝ // 0<t}) (hs : (s:ℝ) ≤ r)
    (Ω S : Set D) (hΩ : IsOpen Ω) (hw : ∀ y ∈ S, c+(s:ℝ) • y ∈ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (R : ℝ) (hR : 0 ≤ R) (h : ∀ j ≤ J+1, ∀ y ∈ S, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) φ (c+(s:ℝ) • y)‖ ≤ R) :
    positiveJets J S (nativePhase φ c s) R ∧
      ∀ j ≤ J, ∀ y ∈ S, ‖iteratedFDeriv ℝ (j+2) (nativePhase φ c s) y‖ ≤ ((s:ℝ)/r)*R := by
  let t := (s:ℝ)/(r:ℝ)
  have ht : 0 ≤ t := div_nonneg s.property.le r.property.le
  have ht1 : t ≤ 1 := (div_le_one r.property).2 hs
  have htr : t*(r:ℝ) = s := div_mul_cancel₀ _ r.property.ne'
  have cost j (hj : j ≤ J+1) y (hy : y ∈ S) :
      ‖iteratedFDeriv ℝ (j+1) (nativePhase φ c s) y‖ ≤ t^j*R := by
    have hreg := (hφ.contDiffAt (hΩ.mem_nhds (hw y hy))).of_le (m:=((j+1:ℕ):ℕ∞ω)) (by simp)
    rw [iteratedFDeriv_nativePhase_succ φ c s j y hreg,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
    calc
      _ = t^j*((r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) φ (c+(s:ℝ) • y)‖) := by rw [← mul_assoc,← mul_pow,htr]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h j hj y hy) (pow_nonneg ht _)
  refine ⟨⟨hR,fun j hj y hy => ?_⟩,?_⟩
  · exact (cost j (by omega) y hy).trans (mul_le_of_le_one_left hR (pow_le_one₀ ht ht1))
  · intro j hj y hy
    apply (cost (j+1) (by omega) y hy).trans
    apply mul_le_mul_of_nonneg_right _ hR
    rw [pow_succ]
    exact mul_le_of_le_one_left ht (pow_le_one₀ ht ht1)

/-- A fixed material potential and physical compact block price the true
vector-valued Hessian remainder before the two widths, signed amplitude
and physical fields are selected. No bound on a completed remainder or
on either pre-combined amplitude-column product occurs in the input. -/
theorem exists_physical_radial_tensor_bound (J : ℕ) (φ : D → ℝ) {K Ω : Set D}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (μ : ℝ) (c : D) (s r : {t : ℝ // 0<t}), (s:ℝ) ≤ 1 → (s:ℝ) ≤ r →
    ∀ (O S : Set D), IsOpen O → S ⊆ O → ∀ (a : D → ℝ) (e p : D → V),
    let point := fun y : D => c+(s:ℝ) • y
    (∀ y ∈ O, point y ∈ K) →
    ContDiffOn ℝ (J+2 : ℕ) a Ω → ContDiffOn ℝ (J+2 : ℕ) e Ω → ContDiffOn ℝ (J+2 : ℕ) p Ω →
    WeightedJetBound (J+2) r (point '' S) a R → WeightedJetBound (J+2) r (point '' S) e R →
    WeightedJetBound (J+2) r (point '' S) p R →
    (∀ j ≤ J+1, ∀ y ∈ S, (r:ℝ)^j*‖iteratedFDeriv ℝ (j+1) φ (point y)‖ ≤ R) →
    JetBudget J nativeScale O S (radialError (a ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point) μ)
      (|μ| * C*((s:ℝ)/r)) := by
  have ht : (2*Real.pi) ≠ 0 := by positivity
  obtain ⟨U,hU,hco⟩ := exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ
    Real.cos Real.contDiff_cos ht Real.cos_periodic J
  obtain ⟨W,hW,hsi⟩ := exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ
    Real.sin Real.contDiff_sin ht Real.sin_periodic J
  let M := R+U+W
  let T := (2:ℝ)^(J+2)*R*R
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hRM : R ≤ M := by dsimp only [M]; linarith
  have hUM : U ≤ M := by dsimp only [M]; linarith
  have hWM : W ≤ M := by dsimp only [M]; linarith
  obtain ⟨C,hC,charge⟩ := radialError_jets (n:=n) (N:=N) J M T (hR.trans hRM) hT
  refine ⟨C,hC,?_⟩
  intro μ c s r hs hsr O S hO hSO a e p point hw ha he hp ba be bp bφ
  have hwΩ : Set.MapsTo point O Ω := fun y hy => hKΩ (hw y hy)
  have hsΩ : point '' S ⊆ Ω := by rintro _ ⟨y,hy,rfl⟩; exact hwΩ (hSO hy)
  have hpt : ContDiffOn ℝ (J+2 : ℕ) point O := (contDiff_const.add (contDiff_id.const_smul (s:ℝ))).contDiffOn
  have htθ : ContDiffOn ℝ (J+2 : ℕ) (nativePhase φ c s) O :=
    ((hφ.of_le (by simp)).comp hpt hwΩ).const_smul ((s:ℝ)⁻¹)
  have product (f : D → V) (hf : ContDiffOn ℝ (J+2 : ℕ) f Ω) (bf : WeightedJetBound (J+2) r (point '' S) f R) :=
    prior_field J c s r hsr S (fun z => a z • f z) T (JetBudget.smul hΩ hsΩ ⟨ha,ba⟩ ⟨hf,bf⟩).2
  have bc := physical_phase_cost J φ c s r hsr Ω S hΩ (fun y hy => hwΩ (hSO hy)) hφ M
    (hR.trans hRM) (fun j hj y hy => (bφ j hj y hy).trans hRM)
  have bcos : WeightedJetBound J nativeScale S (fun y => Real.cos (nativePhase φ c s y)) M := by
    refine ⟨hR.trans hRM,?_⟩
    intro j hj y hy
    simpa only [zero_add,one_pow,one_mul] using (hco 0 c s hs y (hw _ (hSO hy)) j hj).trans hUM
  have bsin : WeightedJetBound J nativeScale S (fun y => Real.sin (nativePhase φ c s y)) M := by
    refine ⟨hR.trans hRM,?_⟩
    intro j hj y hy
    simpa only [zero_add,one_pow,one_mul] using (hsi 0 c s hs y (hw _ (hSO hy)) j hj).trans hWM
  exact charge μ ((s:ℝ)/r) (div_nonneg s.property.le r.property.le) O S hO hSO
    (a ∘ point) (nativePhase φ c s) (e ∘ point) (p ∘ point)
    (ha.comp hpt hwΩ) htθ (he.comp hpt hwΩ) (hp.comp hpt hwΩ) bcos bsin bc.1 bc.2
    (product e he be).1 (product p hp bp).1 (product e he be).2 (product p hp bp).2

end CriticalEmbedding.Installation.NativePhysicalRadialJets
