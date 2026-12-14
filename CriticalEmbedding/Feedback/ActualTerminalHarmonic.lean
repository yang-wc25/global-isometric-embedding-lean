import CriticalEmbedding.Feedback.ActualTerminalStrain

/-! The registered integer phase is fixed by the original extension
germ and the elected wavelength. Its value and all derivatives refer
to the same material, centre and frequency. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.IntegerCarriers
open scoped Classical ContDiff Topology
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Letter" => (ℕ⊕ℕ)

private theorem terminal_harmonic_angle (l : Letter) (k : ℤ) (hp : 0 < k)
    (φ : Letter → X → ℝ) (wave : Letter → ℝ) (positive : 0 < wave l)
    (u : Pos) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*wave l) (c : X) (ξ : StrongDual ℝ X)
    {H : Set X} (angle : ∀ z ∈ H, φ l z = ξ (z-c)) :
    EqOn (materialIntegerPhase (Finsupp.single l k) φ wave)
      (materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun y => ξ (y-c)) (fun _ : Unit => (u:ℝ)^2)) H := by
  have kp : (0:ℝ) < k := by exact_mod_cast hp
  have sq : (registeredHarmonicScale (wave l) k)^2 = (u:ℝ)^2 := by
    rw [registeredHarmonicScale,Real.sq_sqrt (by positivity)]
    exact (div_eq_iff kp.ne').mpr (by rw [mul_comm ((u:ℝ)^2),pulse])
  rw [registered_harmonic_phase l k hp φ wave positive]
  intro z hz
  have two : (2:ℤ) ≠ 0 := by norm_num
  simp only [materialIntegerPhase,Finsupp.prod,Finsupp.support_single l two,
    Finsupp.support_single () two,Finset.prod_singleton,Finsupp.single_eq_same,angle z hz,sq]

/-- A positive harmonic uses the doubled solver at its actual
rescaled width. The angular jet is charged on the complete body and
the same carrier is smooth on the entire owner chart. -/
theorem registered_terminal_harmonic
    {site : MixedPhysicalSite Letter L n M} {count : ℕ}
    (src : Fin count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d : Pos)
    (slot : Fin count) (o : L) (c : X) (ξ : StrongDual ℝ X)
    (source : (src slot).source = o) (center : (src slot).center = c)
    (frequency : (src slot).frequency = ξ)
    (k : ℤ) (hp : 0 < k) (u : Pos) (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    (J : ℕ) {cap : ℝ} (bound : ‖ξ‖ ≤ cap) :
    let wave := chargedWaveRegister count d later
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let key := (Sum.inl slot.val : Letter)
    let carrier := materialIntegerPhase (Finsupp.single key k) (actual.phase o) (actual.wavelength o)
    let phase := materialIntegerPhase (Finsupp.single () (2:ℤ))
      (fun _ : Unit => fun y => ξ (y-c)) (fun _ : Unit => (u:ℝ)^2)
    let η : Pos := ⟨(u:ℝ)^2,sq_pos_of_pos u.property⟩
    let p := (max 1 (2*cap))^(J+1)
    let price := ‖Complex.ofRealCLM‖*p + (2:ℝ)^(J+1)*p*‖Complex.I‖
    actual.wavelength o key = (d:ℝ)^2 ∧
    (∀ z ∈ (src slot).body, actual.phase o key =ᶠ[𝓝 z] fun y => ξ (y-c)) ∧
    EqOn carrier phase (src slot).body ∧
    ForcingJet (J+1) η (site.chart o).target (src slot).body carrier price := by
  intro wave actual key carrier phase η p price
  have width : actual.wavelength o key = (d:ℝ)^2 := by
    change chargedWaveRegister count d later (.inl slot.val) = _
    simp [chargedWaveRegister,slot.isLt]
  have chart : (src slot).chart = site.chart o := congrArg site.chart source
  have registered : actual.phase o key =
      (src slot).extension.phase ∘ ((src slot).chart.symm : X → M) := by
    rw [chart]
    change chargedPhaseRegister src other (.inl slot.val) ∘ ((site.chart o).symm : X → M) = _
    simp only [chargedPhaseRegister,dif_pos slot.isLt]
  have germ (z : X) (hz : z ∈ (src slot).body) :
      actual.phase o key =ᶠ[𝓝 z] fun y => ξ (y-c) := by
    rw [registered,← frequency,← center]
    exact ((src slot).extension.body_germ hz).symm
  have clock : (k:ℝ)*(η:ℝ) = 2*actual.wavelength o key := by rw [width]; exact pulse
  have positive : 0 < actual.wavelength o key := by rw [width]; exact sq_pos_of_pos d.property
  refine ⟨width,germ,terminal_harmonic_angle key k hp (actual.phase o) (actual.wavelength o)
    positive u clock c ξ (fun z hz => (germ z hz).eq_of_nhds),?_⟩
  have inside : (site.chart o).target ⊆ (src slot).chart.target := by simpa only [chart] using (Subset.refl ((src slot).chart.target))
  have measured := (src slot).harmonic_carrier_jet key k hp (actual.phase o)
    (actual.wavelength o) (J+1) η clock registered inside (src slot).extension.bodyIn
  have twice : ‖(2:ℝ) • (src slot).frequency‖ ≤ 2*cap := by
    rw [frequency,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)
  have cost : (max 1 ‖(2:ℝ) • (src slot).frequency‖)^(J+1) ≤ p :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl twice) _
  exact measured.increase (add_le_add
    (mul_le_mul_of_nonneg_left cost (norm_nonneg Complex.ofRealCLM))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost (by positivity))
      (norm_nonneg Complex.I)))

#print axioms registered_terminal_harmonic

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
