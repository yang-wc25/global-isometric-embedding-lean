import CriticalEmbedding.Endpoint.PhysicalPrimaryMetricSum
import CriticalEmbedding.Convergence.PhysicalGaussianSelectorPrice

/-! Compare the actually reconstructed narrow field with the same history
at zero gate radius.  The cutoff acts before reconstruction in both
expressions. The observer scale need not coincide with the fine scale. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing PhysicalSiteSampling
open PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped InnerProductSpace Matrix ComplexOrder
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option Elab.async false

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {d : ℝ // 0 < d}
local notation "Col" => Fin n → MvPolynomial (Fin n) ℂ

/-- Pay the entire normalization AND all derivatives up to m, even if the
raw input is only controlled at the much finer oscillatory clock d². -/
theorem selected_thermal_tail {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (m : ℕ) {γ : ℝ} (pos : 0 < γ) :
    ∃ K > (0:ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    let e := blockExponent stage
    let d := Real.sqrt (a^(e+2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    ∀ y : X, 1 ≤ (3*ρ)*‖y‖ →
      gain * (Real.exp (-γ*‖y‖^2))^2 ≤
        (d^2)^m * (K * a^(1/8+1/40:ℝ) * Real.exp (-γ*‖y‖^2)) := by
  let E₀ := blockExponent stage
  let F₀ := E₀ + 2*fourthExitSlope stage
  let G₀ := 3*E₀ + E₀/32
  obtain ⟨q,hq⟩ := exists_nat_gt ((G₀ + F₀*m + (1/8+1/40))/par.β)
  have order : G₀ + F₀*m + (1/8+1/40) ≤ par.β*(q:ℝ) := by
    rw [mul_comm par.β]
    exact ((div_lt_iff₀ par.beta_pos).mp hq).le
  let C := ((2*q).factorial:ℝ)*Real.exp (1+1/(2*γ))
  have hp : 0 < C := mul_pos (by exact_mod_cast (2*q).factorial_pos) (Real.exp_pos _)
  refine ⟨36^q*C,by positivity,?_⟩
  intro a ha ha₁ e d ρ gain y large
  have ap : 0 < a^par.β := Real.rpow_pos_of_pos ha _
  have radius : 1 ≤ (36*a^par.β)*(1+‖y‖)^2 := by
    calc
      _ ≤ ((3*ρ)*‖y‖)^2 := one_le_pow₀ (n:=2) large
      _ = (36*a^par.β)*‖y‖^2 := by
        dsimp only [ρ]
        rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ap.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (le_add_of_nonneg_left zero_le_one) 2) (by positivity)
  have power : 1 ≤ (36*a^par.β)^q*(1+‖y‖)^(2*q) := by
    rw [pow_mul,←mul_pow]
    exact one_le_pow₀ (n:=q) radius
  let decay := Real.exp (-γ*‖y‖^2)
  have absorb : (1+‖y‖)^(2*q)*decay ≤ C := by
    exact (absorb_gaussian_power (2*q) pos ‖y‖ (norm_nonneg _)).trans
      (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))))
  have tail : decay ≤ (36:ℝ)^q * C * a^(par.β*(q:ℝ)) := by
    calc
      _ ≤ ((36*a^par.β)^q*(1+‖y‖)^(2*q))*decay := le_mul_of_one_le_left (Real.exp_pos _).le power
      _ ≤ (36*a^par.β)^q*C := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left absorb (by positivity)
      _ = _ := by rw [mul_pow,← Real.rpow_natCast (a^par.β) q,← Real.rpow_mul ha.le]; ring
  have pay : gain * a^(par.β*(q:ℝ)) ≤ (d^2)^m*a^(1/8+1/40:ℝ) := by
    dsimp only [gain,d]
    rw [Real.sq_sqrt (Real.rpow_nonneg ha.le _),←Real.rpow_natCast (a^(e+2*fourthExitSlope stage)) m,
      ←Real.rpow_mul ha.le (e+2*fourthExitSlope stage) m,
      ←Real.rpow_mul ha.le,←Real.rpow_add ha,←Real.rpow_add ha,←Real.rpow_add ha]
    apply Real.rpow_le_rpow_of_exponent_ge ha ha₁
    dsimp only [e]
    dsimp only [G₀,F₀,E₀] at order
    linarith only [order]
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
    (Real.rpow_pos_of_pos ha _)
  calc
    _ = gain * decay * decay := by dsimp only [decay]; ring
    _ ≤ gain * ((36:ℝ)^q*C*a^(par.β*(q:ℝ))) * decay := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left tail gp.le) (Real.exp_pos _).le
    _ = (36:ℝ)^q*C*(gain*a^(par.β*(q:ℝ)))*decay := by ring
    _ ≤ (36:ℝ)^q*C*((d^2)^m*a^(1/8+1/40:ℝ))*decay := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left pay (by positivity)) (Real.exp_pos _).le
    _ = _ := by dsimp only [decay]; ring
#print axioms selected_thermal_tail

def radialGram (R : Bool → X → Y) (u v : X) (z : X) : ℝ :=
  (1/2:ℝ) * (inner ℝ (fderiv ℝ (R false) z u) (fderiv ℝ (R false) z v) +
    inner ℝ (fderiv ℝ (R true) z u) (fderiv ℝ (R true) z v))

private theorem radialGram_price {m : ℕ} {ell : Pos} {O : Set X} {x : X}
    (op : IsOpen O) (hit : x ∈ O) {C : ℝ} {R : Bool → X → Y} {u v : X}
    (jets : ∀ im : Bool, ∀ w : X,
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (R im) z w) (C*‖w‖)) :
    ForcingJet m ell O {x} (radialGram R u v) (2^m*(C:ℝ)^2*‖u‖ * ‖v‖) := by
  have inside : {x} ⊆ O := singleton_subset_iff.mpr hit
  let dot : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have short : ‖dot‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun g => norm_inner_le_norm f g)
  have cost (im : Bool) := ForcingJet.bilinear op inside dot short (jets im u) (jets im v)
  have raw := ForcingJet.scale op inside (1/2:ℝ) (ForcingJet.add op inside (cost false) (cost true))
  exact raw.increase (le_of_eq (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; ring))

/-- Convert the velocity quotes at d² into a normalized tail on *any*
observer scale w≤1.  The two energies coincide as germs inside the gate. -/
private theorem selected_gate_transfer {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (m : ℕ) {γ : ℝ} (pos : 0 < γ) :
    ∃ K > (0:ℝ), ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    let e := blockExponent stage
    let d := Real.sqrt (a^(e+2*fourthExitSlope stage))
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    ∀ (w ell : Pos), (w:ℝ) ≤ 1 → (ell:ℝ) = d^2 →
    ∀ (O : Set X), IsOpen O → ∀ x ∈ O, ∀ (y u v : X) (C mass : ℝ)
      (R B : Bool → X → Y),
    (∀ im : Bool, ∀ h : X,
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (R im) z h) (C*Real.exp (-γ*‖y‖^2)*‖h‖)) →
    (∀ im : Bool, ∀ h : X,
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (B im) z h) (C*Real.exp (-γ*‖y‖^2)*‖h‖)) →
    ((3*ρ)*‖y‖ < 1 → radialGram R u v =ᶠ[𝓝 x] radialGram B u v) →
    ForcingJet m w O {x} (fun z ↦ gain*(mass*radialGram R u v z-mass*radialGram B u v z))
      (|mass| *K*(C:ℝ)^2*‖u‖ * ‖v‖*a^(1/8+1/40:ℝ)*Real.exp (-γ*‖y‖^2)) := by
  obtain ⟨K,kp,absorb⟩ := selected_thermal_tail par m pos
  refine ⟨2^(m+1)*K,by positivity,?_⟩
  intro a ap small e d ρ gain w ell h₁ he O op x hx y u v C mass R B left right germ
  have inside : {x} ⊆ O := singleton_subset_iff.mpr hx
  have rg := radialGram_price (u:=u) (v:=v) op hx left
  have bg := radialGram_price (u:=u) (v:=v) op hx right
  have delta := ForcingJet.sub op inside rg bg
  have raw := ForcingJet.scale op inside gain (ForcingJet.scale op inside mass delta)
  let f := fun z ↦ gain*(mass*radialGram R u v z-mass*radialGram B u v z)
  let price := |mass| *(2^(m+1)*K)*(C:ℝ)^2*‖u‖ * ‖v‖*a^(1/8+1/40:ℝ)*Real.exp (-γ*‖y‖^2)
  have trueJet := ForcingJet.congr (g:=f) op inside raw (by
    intro z _
    change gain*(mass*radialGram R u v z-mass*radialGram B u v z) =
      gain*(mass*(radialGram R u v z-radialGram B u v z))
    exact congrArg (fun t : ℝ ↦ gain*t) (mul_sub mass _ _).symm)
  have hp : 0 ≤ price := by dsimp only [price]; positivity
  refine ⟨trueJet.smooth,trueJet.budget.1,hp,?_⟩
  intro i hi z hz
  rw [mem_singleton_iff] at hz
  subst z
  change (w:ℝ)^i * ‖iteratedFDeriv ℝ i f x‖ ≤ price
  by_cases core : (3*ρ)*‖y‖ < 1
  · have van : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [germ core] with z hz
      simp only [f,hz,sub_self,mul_zero]
    rw [(van.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact hp
  have upper : (ell:ℝ) ≤ 1 := by
    rw [he,show d^2=a^(e+2*fourthExitSlope stage) from Real.sq_sqrt (Real.rpow_nonneg ap.le _)]
    exact Real.rpow_le_one ap.le small (add_nonneg (blockExponent_pos stage).le
      (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le))
  have gp : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ap _) _)
    (Real.rpow_pos_of_pos ap _)
  apply le_of_mul_le_mul_left _ (pow_pos ell.property m)
  calc
    _ ≤ (ell:ℝ)^i * ‖iteratedFDeriv ℝ i f x‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (pow_nonneg ell.property.le m)
        (pow_le_one₀ w.property.le h₁)).trans
        (pow_le_pow_of_le_one ell.property.le upper hi)) (norm_nonneg _)
    _ ≤ _ := trueJet.budget.2.2 i hi x rfl
    _ = (|mass| *2^(m+1)*(C:ℝ)^2*‖u‖ * ‖v‖) * (gain*(Real.exp (-γ*‖y‖^2))^2) := by
      rw [abs_of_pos gp,pow_succ (2:ℝ) m]
      ring
    _ ≤ (|mass| *2^(m+1)*(C:ℝ)^2*‖u‖ * ‖v‖) *
        ((d^2)^m * (K*a^(1/8+1/40:ℝ)*Real.exp (-γ*‖y‖^2))) :=
      mul_le_mul_of_nonneg_left (absorb ap small y (not_lt.mp core)) (by positivity)
    _ = _ := by rw [he]; dsimp only [price]; ring

section Actual

variable {k : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Qn" => CriticalEmbedding.E k

/-- Locality is used before differentiation. This is not commuting a
nonconstant aperture past the reconstruction operator. -/
theorem selected_gate_germ (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ)
    (G : X → Y) (frame : X → Qn →L[ℝ] Y) (str : X → Qn →L[ℝ] Qn)
    (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
    (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H) (pos : (phaseImaginaryWeight H).PosDef)
    (ξ : StrongDual ℝ X) (c : X) (d τ : ℝ) (nn : 0 ≤ τ) (vs : List Col)
    (x u v : X) (core : τ*‖primaryOffset c d x‖ < 1) :
    let C := fun t im ↦ physicalCutChannel χ H hs pos ξ c d t vs im
    let R := fun t im ↦ reconstructedPosition j σ G (C t im) frame str
    radialGram (R τ) u v =ᶠ[𝓝 x] radialGram (R 0) u v := by
  intro C R
  let U := {z | ‖τ • primaryOffset c d z‖ < 1}
  have op : IsOpen U :=
    isOpen_lt (((continuous_id.sub continuous_const).const_smul d⁻¹).const_smul τ).norm continuous_const
  have live : x ∈ U := by
    change ‖τ • primaryOffset c d x‖ < 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    exact core
  have cut (im : Bool) : EqOn (C τ im) (C 0 im) U := by
    intro z hz
    change χ (τ • primaryOffset c d z) • _ = χ ((0:ℝ) • primaryOffset c d z) • _
    rw [unit _ hz,zero_smul,unit 0 (by simp)]
  have eq (im : Bool) : EqOn (R τ im) (R 0 im) U :=
    fun _ hz ↦ reconstructedPosition_congr_germ j σ G frame str
      ((cut im).eventuallyEq_of_mem (op.mem_nhds hz))
  filter_upwards [op.mem_nhds live] with z hz
  unfold radialGram
  rw [((eq false).eventuallyEq_of_mem (op.mem_nhds hz)).fderiv_eq (𝕜:=ℝ),
    ((eq true).eventuallyEq_of_mem (op.mem_nhds hz)).fderiv_eq (𝕜:=ℝ)]

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] {base : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {Θ J : Type*}

/-- An actual selected chart mean is the derivative Gram of its
unchanged native positions, times the exact occurrence mass. -/
theorem selected_native_gram (Z : Θ → FixedGaussianMaterial base)
    {jac : ℝ} (α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
    (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ j, 0 ≤ weight j)
    (i : J) (u v : X) (R : Bool → X → Y) :
    let T := Z (pick i)
    let mass := weight i * (jac * (α^2 * intensity (pick i)))
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    T.nativeReal = R false → T.nativeImag = R true →
    ∀ z ∈ T.chart.target, V.chartMean T.chart i z u v = mass * radialGram R u v z := by
  intro T mass V re im z hz
  let A := FixedGaussianMaterial.family Z
  have he : T.chart ∈ maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (base.atlas.smoothChart T.source) (base.center _) base.scale
  have r (w : X) : weightChartVelocity T.chart (A.realPosition (pick i)) z w =
      fderiv ℝ (R false) z w := by
    rw [←re]
    exact (fderiv_chart_repr_apply (A.realPosition (pick i)) T.chart he hz
      ((A.realSmooth (pick i)).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
      (congrArg (fun b : X →L[ℝ] Y ↦ b w) ((T.real_spec.2.2 z hz).fderiv_eq (𝕜:=ℝ)))
  have b (w : X) : weightChartVelocity T.chart (A.imagPosition (pick i)) z w =
      fderiv ℝ (R true) z w := by
    rw [←im]
    exact (fderiv_chart_repr_apply (A.imagPosition (pick i)) T.chart he hz
      ((A.imagSmooth (pick i)).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
      (congrArg (fun b : X →L[ℝ] Y ↦ b w) ((T.imag_spec.2.2 z hz).fderiv_eq (𝕜:=ℝ)))
  rw [show V.chartMean T.chart i z = mass • A.chartMean T.chart (pick i) z from
    freshRadialPhysical_chart Z α intensity pick weight hj hi hw T.chart i z]
  change mass * ((1/2:ℝ) *
    (inner ℝ (weightChartVelocity T.chart (A.realPosition (pick i)) z u)
      (weightChartVelocity T.chart (A.realPosition (pick i)) z v) +
     inner ℝ (weightChartVelocity T.chart (A.imagPosition (pick i)) z u)
      (weightChartVelocity T.chart (A.imagPosition (pick i)) z v))) = _
  simp only [r,b,radialGram]

end Actual

/-- The price is fixed *before* the history, site, spatial or angular
node and its gain. The left side includes the actual halo guard, even at
zero mass; the comparison reads the uncut covector of the same history. -/
theorem selected_history_tail {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (m : ℕ) {γ : ℝ} (pos : 0 < γ) :
    ∃ K > (0:ℝ), ∀ {k : ℕ} {S M L Θ J : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      [FiniteDimensional ℝ S] [Fintype L] [TopologicalSpace M]
      [ChartedSpace X M] [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M]
      {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
      (Z : Θ → FixedGaussianMaterial site)
      (jac α : ℝ) (intensity : Θ → ℝ) (pick : J → Θ) (weight : J → ℝ)
      (hj : 0 ≤ jac) (hi : ∀ θ, 0 ≤ intensity θ) (hw : ∀ i, 0 ≤ weight i)
      (i : J) (j : S ≃ₗ[ℝ] SymmetricSquare X) (σ : ℝ) (G : X → Y)
      (frame : X → E k →L[ℝ] Y) (str : X → E k →L[ℝ] E k)
      (χ : X → ℝ) (unit : ∀ y : X, ‖y‖ < 1 → χ y = 1)
      (H : Matrix (Fin n) (Fin n) ℂ) (hs : H.transpose = H) (hp : (phaseImaginaryWeight H).PosDef)
      (vs : List Col) (w ell : Pos) (O : Set X) (op : IsOpen O)
      (x u v : X) (hit : x ∈ O) (C : ℝ),
    let T := Z (pick i)
    let a := site.amplitude
    let e := blockExponent stage
    let d := (T.width:ℝ)
    let ρ := 2*Real.sqrt (a^par.β)
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let y := primaryOffset T.center d x
    let R := fun t im ↦ reconstructedPosition j σ G
      (physicalCutChannel χ H hs hp T.frequency T.center d t vs im) frame str
    let mass := weight i * (jac * (α^2 * intensity (pick i)))
    let V := freshRadialSelected (freshRadialPhysical Z α) jac α intensity pick weight
    0 < a → a ≤ 1 → d = Real.sqrt (a^(e+2*fourthExitSlope stage)) →
    (w:ℝ) ≤ 1 → (ell:ℝ) = d^2 → O ⊆ T.chart.target →
    T.nativeReal = R (3*ρ) false → T.nativeImag = R (3*ρ) true →
    (∀ t ∈ ({3*ρ,0} : Set ℝ), ∀ im : Bool, ∀ h : X,
      ForcingJet m ell O {x} (fun z ↦ fderiv ℝ (R t im) z h) (C*Real.exp (-γ*‖y‖^2)*‖h‖)) →
    ForcingJet m w O {x} (fun z ↦ gain * (V.chartMean T.chart i z u v - mass*radialGram (R 0) u v z))
      (|mass| *K*(C:ℝ)^2*‖u‖ * ‖v‖*a^(1/8+1/40:ℝ)*Real.exp (-γ*‖y‖^2)) := by
  obtain ⟨K,kp,raw⟩ := selected_gate_transfer par m pos
  refine ⟨K,kp,?_⟩
  intro k S M L Θ J _ _ _ _ _ _ _ _ site Z jac α intensity pick weight hj hi hw
    i j σ G frame str χ unit H hs hp vs w ell O op x u v hit C T a e d ρ gain y R mass V
    ap small band hw₁ tick target re im priced
  have radius : 0 ≤ 3*ρ := by dsimp only [ρ]; positivity
  have paid := raw ap small w ell hw₁ (tick.trans (congrArg (fun z : ℝ ↦ z^2) band))
    O op x hit y u v C mass (R (3*ρ)) (R 0) (priced (3*ρ) (by simp)) (priced 0 (by simp))
    (selected_gate_germ j σ G frame str χ unit H hs hp T.frequency T.center d (3*ρ) radius vs x u v)
  apply ForcingJet.congr op (singleton_subset_iff.mpr hit) paid
  intro z hz
  exact congrArg (fun t : ℝ ↦ gain * (t - mass*radialGram (R 0) u v z))
    (selected_native_gram Z α intensity pick weight hj hi hw i u v (R (3*ρ)) re im z (target hz))

#print axioms selected_gate_germ
#print axioms selected_native_gram
#print axioms selected_history_tail
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
