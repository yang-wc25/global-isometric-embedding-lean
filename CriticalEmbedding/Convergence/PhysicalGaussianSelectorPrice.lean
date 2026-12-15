import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles
import CriticalEmbedding.Convergence.PhysicalSelectedPrimaryRows

/-! Choose a weighted price for the recovered envelope before choosing
an angular node or its actual width. Both the reconstructed Gaussian
estimate and the native one-coefficient chart mark are supported. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
local notation "UnitWidth" => (⟨1,one_pos⟩ : {s : ℝ // 0 < s})

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false

theorem selected_decay_bound (p : ℕ) {a : ℝ} (pos : 0 < a) (B : ℝ) (y : X) :
    (1+‖y‖)^p*(B*Real.exp (-a*‖y‖^2))^2 ≤
      B^2*((p.factorial:ℝ)*Real.exp (1+1/(2*a))) := by
  let e := Real.exp (-a*‖y‖^2)
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (sq_nonneg _))
  have price := (absorb_gaussian_power p pos ‖y‖ (norm_nonneg _)).trans
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))
  calc
    _ = B^2*((1+‖y‖)^p*(e*e)) := by dsimp only [e]; ring
    _ ≤ B^2*((1+‖y‖)^p*e) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right e0.le e1) (by positivity)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left price (sq_nonneg _)
#print axioms selected_decay_bound

/-- A width-independent profile gate: the input may be the result of
polynomial reconstruction rather than one rank-one chart amplitude. -/
theorem selected_profile_decay (N p : ℕ) {γ : ℝ} (pos : 0 < γ) {B : ℝ≥0}
    {a b : X → Y}
    (paid : ∀ y : X,
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • a z)
        ((B:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • b z)
        ((B:ℝ)*Real.exp (-γ*‖y‖^2))) :
    let Cstar := (B:ℝ)^2*((p.factorial:ℝ)*Real.exp (1+1/(2*γ)))
    ∀ y : X, ∃ feePoint : ℝ, (1+‖y‖)^p*feePoint^2 ≤ Cstar ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • a z) feePoint ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • b z) feePoint :=
  fun y ↦ ⟨_,selected_decay_bound p pos (B:ℝ) y,paid y⟩
#print axioms selected_profile_decay

private abbrev PackedGaussian (n : ℕ) :=
  ℝ × StrongDual ℝ (CriticalEmbedding.E n) ×
  (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)) ×
  (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)) ×
  CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)

private theorem packed_product_finite {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (U × V) := by infer_instance

private theorem packed_operator_finite {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (U →L[ℝ] V) := by infer_instance

private theorem packed_finite : FiniteDimensional ℝ (PackedGaussian n) := by
  letI : FiniteDimensional ℝ (StrongDual ℝ X) := packed_operator_finite (U:=X) (V:=ℝ)
  letI : FiniteDimensional ℝ (X →L[ℝ] StrongDual ℝ X) := packed_operator_finite
  letI : FiniteDimensional ℝ (Y × Y) := packed_product_finite
  letI : FiniteDimensional ℝ ((X →L[ℝ] StrongDual ℝ X) × (Y × Y)) := packed_product_finite
  letI : FiniteDimensional ℝ ((X →L[ℝ] StrongDual ℝ X) ×
    (X →L[ℝ] StrongDual ℝ X) × Y × Y) := packed_product_finite
  letI : FiniteDimensional ℝ (StrongDual ℝ X ×
    (X →L[ℝ] StrongDual ℝ X) × (X →L[ℝ] StrongDual ℝ X) × Y × Y) := packed_product_finite
  exact packed_product_finite (U:=ℝ)
    (V:=StrongDual ℝ X × (X →L[ℝ] StrongDual ℝ X) × (X →L[ℝ] StrongDual ℝ X) × Y × Y)

private def packedGaussian (p : PackedGaussian n) : PolynomialMark (Fin 1) n (criticalDim n) :=
  ⟨p.1,1,p.2.1,p.2.2.1,p.2.2.2.1,fun _ ↦ p.2.2.2.2.1,fun _ ↦ p.2.2.2.2.2⟩

private theorem smooth_packedGaussian :
    PolynomialMarkSmooth (packedGaussian (n:=n)) where
  width := contDiff_fst
  weight := contDiff_const
  frequency := contDiff_snd.fst
  damping := contDiff_snd.snd.fst
  chirp := contDiff_snd.snd.snd.fst
  realCoeff _ := contDiff_snd.snd.snd.snd.fst
  imagCoeff _ := contDiff_snd.snd.snd.snd.snd

/-- Exactly the two inequalities of PolynomialGaussianBounds, not a
further supremum assumption on the chosen sheet or on its angular grid. -/
theorem bounded_singleton_profiles
    (χ : X → ℝ) (smooth : ContDiff ℝ ∞ χ) (support : HasCompactSupport χ)
    (coordinate : Fin n → X →L[ℝ] ℝ) (grade : Fin 1 → ℕ) (power : Fin 1 → Fin n → ℕ)
    (N p : ℕ) (damp value : ℝ) (pos : 0 < damp) :
    ∃ Cstar : ℝ, 0 ≤ Cstar ∧
    ∀ (G : PolynomialMark (Fin 1) n (criticalDim n)), G.weight = 1 → G.width ∈ Icc (0:ℝ) 1 →
      (∀ u : X, damp*‖u‖^2 ≤ G.damping u u) →
      ‖(G.frequency,(G.damping,(G.chirp,(G.realCoeff 0,G.imagCoeff 0))))‖ ≤ value →
    ∀ (gate : ℝ), gate ∈ Icc (0:ℝ) 1 → ∀ y : X, ∃ feePoint : ℝ, (1+‖y‖)^p*feePoint^2 ≤ Cstar ∧
      ∀ im : Bool, ForcingJet (N+1) UnitWidth univ {y}
        (growingPrimaryProfile G χ coordinate grade power true im gate) feePoint := by
  letI : FiniteDimensional ℝ (PackedGaussian n) := packed_finite (n:=n)
  letI : ProperSpace (PackedGaussian n) := FiniteDimensional.proper ℝ _
  let P := packedGaussian (n:=n)
  let S := {x : PackedGaussian n | ∀ u : X, damp*‖u‖^2 ≤ (P x).damping u u}
  have closed : IsClosed S := by
    have describe : S = ⋂ u : X, {x : PackedGaussian n | damp*‖u‖^2 ≤ (P x).damping u u} := by
      ext x
      simp only [S,mem_setOf_eq,mem_iInter]
    rw [describe]
    apply isClosed_iInter
    intro u
    have basic : Continuous (fun x : PackedGaussian n ↦ (P x).damping) :=
      (smooth_packedGaussian (n:=n)).damping.continuous
    exact isClosed_le continuous_const
      ((basic.clm_apply (show Continuous (fun _ : PackedGaussian n ↦ u) from continuous_const)).clm_apply (show Continuous (fun _ : PackedGaussian n ↦ u) from continuous_const))
  let K := Metric.closedBall (0:PackedGaussian n) (max 1 value) ∩ S
  have compact : IsCompact K := (isCompact_closedBall _ _).inter_right closed
  obtain ⟨B,hB,moment⟩ := growingPrimary_position_moments P smooth_packedGaussian χ support smooth
    coordinate grade power K compact damp pos (fun _ hx ↦ hx.2) (N+1) 0
  let C₀ := B^2 * ((p.factorial:ℝ)*Real.exp (1+1/(2*(damp/4))))
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  intro G normed width floor bounded gate valid y
  let v : PackedGaussian n := (G.width,(G.frequency,(G.damping,
    (G.chirp,(G.realCoeff 0,G.imagCoeff 0)))))
  have representation : P v = G := by
    dsimp only [P,packedGaussian,v]
    have hr : (fun _ : Fin 1 ↦ G.realCoeff 0) = G.realCoeff := by funext i; fin_cases i; rfl
    have hi : (fun _ : Fin 1 ↦ G.imagCoeff 0) = G.imagCoeff := by funext i; fin_cases i; rfl
    rw [hr,hi,←normed]
  have mem : v ∈ K := by
    constructor
    · rw [Metric.mem_closedBall,dist_zero_right]
      change ‖(G.width,(G.frequency,(G.damping,(G.chirp,(G.realCoeff 0,G.imagCoeff 0)))))‖ ≤ _
      rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg width.1]
      exact max_le_max width.2 bounded
    · change ∀ u : X, damp*‖u‖^2 ≤ (P v).damping u u
      rw [representation]
      exact floor
  let e := Real.exp (-(damp/4)*‖y‖^2)
  have e0 : 0 < e := Real.exp_pos _
  refine ⟨B*e,?_,?_⟩
  · exact selected_decay_bound p (show 0 < damp/4 by positivity) B y
  intro im
  have s := growingPrimaryProfile_smooth G χ smooth coordinate grade power true im gate
  refine ⟨s.contDiffOn,s.contDiffOn.of_le (by simp),mul_nonneg hB.le e0.le,?_⟩
  intro j hj z hz
  rw [mem_singleton_iff] at hz
  subst z
  have q := moment true im gate valid v mem y j hj
  rw [representation,pow_zero,one_mul] at q
  change (1:ℝ)^j*‖iteratedFDeriv ℝ j (growingPrimaryProfile G χ coordinate grade power true im gate) y‖ ≤ _
  rw [one_pow,one_mul]
  exact q
#print axioms bounded_singleton_profiles

/-- One selected occurrence is charged to its actual mass, with no
dependence on the number of angular nodes or selected directions.
The two prices are stated separately: no O(d) factor is claimed for
the full kernel row. -/
theorem selected_uniform_mass (N : ℕ) (κ value : ℝ) (K μ A Cstar : ℝ)
    (hk : 0 ≤ κ) (km : 0 ≤ K) (hm : 0 ≤ μ) (am : 0 ≤ A) (cm : 0 ≤ Cstar)
    (jac α intensity weight : ℝ) (hj : 0 ≤ jac) (hi : 0 ≤ intensity) (hw : 0 ≤ weight)
    (ξ : StrongDual ℝ X) (bound : ‖ξ‖ ≤ value)
    (d u : ℝ) (hd : d ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) :
    let ρ := Real.sqrt weight * Real.sqrt (jac*(α^2*intensity))
    let mass := weight * (jac*(α^2*intensity))
    let fee := (2:ℝ)^N * |ρ|
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    let raw := |ρ| * (1+(2:ℝ)^N*‖ξ‖)
    let L₀ := (2:ℝ)^N*μ*(κ*((2:ℝ)^N*raw*raw))
    let envelope := (2:ℝ)^N*μ*(κ*((2:ℝ)^N*(1+(2:ℝ)^N*value)^2))
    let baseFee := (2:ℝ)^N*μ*((2:ℝ)^N*(2:ℝ)^N*(2:ℝ)^N)/2
    let full := (2:ℝ)^N*envelope*(1+A)*Cstar/2
    let gain := (2:ℝ)^N*envelope*A*Cstar + 2*K*baseFee*Cstar
    (2:ℝ)^N*L₀*(1+A)*Cstar/2 ≤ full*mass ∧
    ((2:ℝ)^N*L₀*u*A*Cstar)*d+(2*(K*u*cap)*Cstar)*d^2 ≤ gain*mass*u*d := by
  intro ρ mass fee cap raw L₀ envelope baseFee full gain
  have vp : 0 ≤ value := (norm_nonneg _).trans bound
  have same : |ρ|^2 = mass := by
    dsimp only [ρ,mass]
    rw [sq_abs,mul_pow,Real.sq_sqrt hw,Real.sq_sqrt (show 0 ≤ jac*(α^2*intensity) by positivity)]
  have fee₀ : cap = baseFee*mass := by
    rw [←same]
    unfold cap fee baseFee
    ring
  have charge : L₀ ≤ envelope*mass := by
    rw [←same]
    calc
      _ = (2:ℝ)^N*μ*(κ*((2:ℝ)^N*|ρ|^2*(1+(2:ℝ)^N*‖ξ‖)^2)) := by unfold L₀ raw; ring
      _ ≤ (2:ℝ)^N*μ*(κ*((2:ℝ)^N*|ρ|^2*(1+(2:ℝ)^N*value)^2)) := by gcongr
      _ = _ := by unfold envelope; ring
  have pos := hd.1
  have small : d^2 ≤ d := by rw [sq]; exact mul_le_of_le_one_right pos hd.2
  have mc : 0 ≤ cap := by unfold cap fee; positivity
  constructor
  · calc
      _ ≤ (2:ℝ)^N*(envelope*mass)*(1+A)*Cstar/2 := by gcongr
      _ = _ := by unfold full; ring
  · calc
      _ ≤ ((2:ℝ)^N*(envelope*mass)*u*A*Cstar)*d+(2*(K*u*cap)*Cstar)*d := by gcongr
      _ = _ := by rw [fee₀]; unfold gain; ring
#print axioms selected_uniform_mass


section Selection
variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] {Θ J : Type*}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

/-- Recovered histories use their own envelope estimate. At zero
aperture the selected positions vanish by zero mass, while the same
unchanged material source still supplies the preselected jet price. -/
theorem selected_history_positions {site : Site} (Z : Θ → FixedGaussianMaterial site)
    (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (N p : ℕ) {γ : ℝ} (pos : 0 < γ) {B : ℝ≥0}
    (paid : ∀ θ y,
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).realShape z)
        ((B:ℝ)*Real.exp (-γ*‖y‖^2)) ∧
      ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • (Z θ).imagShape z)
        ((B:ℝ)*Real.exp (-γ*‖y‖^2))) :
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    let Cstar := (B:ℝ)^2*((p.factorial:ℝ)*Real.exp (1+1/(2*γ)))
    ∀ i : J,
      let T := Z (pick i)
      let ρ := Real.sqrt (weight i)*Real.sqrt (jac*(α^2*intensity (pick i)))
      EqOn (V.realPosition i ∘ (T.chart.symm : X → M)) (ρ • T.nativeReal) T.chart.target ∧
      EqOn (V.imagPosition i ∘ (T.chart.symm : X → M)) (ρ • T.nativeImag) T.chart.target ∧
      ∀ y : X, ∃ feePoint : ℝ, (1+‖y‖)^p*feePoint^2 ≤ Cstar ∧
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • T.realShape z) feePoint ∧
        ForcingJet (N+1) UnitWidth univ {y} (fun z ↦ GaussianPrimary.envelope z • T.imagShape z) feePoint := by
  intro V Cstar i T ρ
  have e := selected_primary_positions Z jac α intensity pick weight i
  refine ⟨?_,?_,selected_profile_decay N p pos (paid (pick i))⟩
  · intro z hz
    change V.realPosition i (T.chart.symm z) = ρ • T.nativeReal z
    have a : V.realPosition i = ρ • T.onManifold T.nativeReal := e.1
    rw [a,Pi.smul_apply]
    exact congrArg (fun u : Y ↦ ρ • u) (T.real_spec.2.2 z hz).eq_of_nhds
  · intro z hz
    change V.imagPosition i (T.chart.symm z) = ρ • T.nativeImag z
    have a : V.imagPosition i = ρ • T.onManifold T.nativeImag := e.2
    rw [a,Pi.smul_apply]
    exact congrArg (fun u : Y ↦ ρ • u) (T.imag_spec.2.2 z hz).eq_of_nhds
#print axioms selected_history_positions
end Selection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
