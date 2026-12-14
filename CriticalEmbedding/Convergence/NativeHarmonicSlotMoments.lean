import CriticalEmbedding.Feedback.ActualPrimaryMoment
import CriticalEmbedding.Convergence.NativeHarmonicSampling
import CriticalEmbedding.Convergence.PhysicalForcingSeedBudget

/-!
# The first moment price on the elected lattice

An occupied slot carries distances to the chart room and to the
actual lattice point. Use the latter at the original anchor. Even for
a center outside the gate ball this costs only one factor of the
inverse angular scale per moment.
-/

noncomputable section
open Set Metric Manifold IsManifold
open scoped ContDiff NNReal
namespace CriticalEmbedding.Convergence
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {d : ℝ // 0 < d}

/-- The invoice at the original width suffices at the larger primary width.
The constant 2 accounts for the narrowest of the four harmonics. -/
private theorem native_harmonic_radius_transfer (d : Pos) (u H h β : ℝ)
    (mass : ∀ p : ℕ, (max 1 (u/(d:ℝ)))^p ≤ H^p*h^(-((p:ℝ)*β))) :
    ∀ p : ℕ, (2 * max 1 (u/(registeredPrimaryWidth d:ℝ)))^p ≤
      (2*H)^p*h^(-((p:ℝ)*β)) := by
  have width : (d:ℝ) ≤ (registeredPrimaryWidth d:ℝ) := by
    apply (sq_le_sq₀ d.property.le (registeredPrimaryWidth d).property.le).mp
    rw [registeredPrimaryWidth_sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  have scale : max 1 (u/(registeredPrimaryWidth d:ℝ)) ≤ max 1 (u/(d:ℝ)) := by
    apply max_le (le_max_left _ _)
    by_cases hu : 0 ≤ u
    · exact (div_le_div_of_nonneg_left hu d.property width).trans (le_max_right _ _)
    · exact ((div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu)
        (registeredPrimaryWidth d).property.le).trans zero_le_one).trans (le_max_left _ _)
  intro p
  rw [mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) scale p).trans (mass p))
    (pow_nonneg (by norm_num) p)

/-- A fixed source rate times the initial projection and moment price.
Here `loss` counts only the extra loss from the first moment. -/
def nativeHarmonicFirstRate (source : ForcingSeedRate) (p m : ℕ) (H a b fee : ℝ)
    (loss : ℝ≥0) : ForcingSeedRate :=
  source.times ⟨((2*H)^p*((2:ℝ)^m*(a+b)*fee/2)).toNNReal,loss⟩

/-- The order of the stage, and therefore its power of the wavelength,
does not change when buying the first reading. -/
theorem native_harmonic_moment_payment
    {h δ β τ R H : ℝ} {order : ℕ} (hp : 0 < h) (small : h ≤ 1)
    (dp : 0 < δ) (hn : 1 ≤ H) (rn : 0 ≤ R) (p m : ℕ)
    (mass : R^p ≤ (2*H)^p*h^(-((p:ℝ)*β)))
    (loss : ℝ≥0) (enough : (p:ℝ)*β ≤ (loss:ℝ)*τ)
    (a b fee : ℝ) (na : 0 ≤ a) (nb : 0 ≤ b) (nf : 0 ≤ fee)
    (source : ForcingSeedRate) :
    let price := source.value h δ τ order
    (nativeHarmonicFirstRate source p m H a b fee loss).Pays h δ τ order
      (R^p*((2:ℝ)^m*(a*price+b*price)*fee/2)) := by
  intro price
  let K := (2:ℝ)^m*(a+b)*fee/2
  have price0 : 0 ≤ price := source.value_nonneg hp.le dp.le τ order
  have H0 := zero_le_one.trans hn
  have kn : 0 ≤ K := by unfold K; positivity
  have hn' : 0 ≤ (2*H)^p := by positivity
  let extra : ForcingSeedRate := ⟨((2*H)^p*K).toNNReal,loss⟩
  have absorb : h^(-((p:ℝ)*β)) ≤ h^(-(loss:ℝ)*τ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hp small
    rw [neg_mul]
    exact neg_le_neg enough
  have radius := mass.trans (mul_le_mul_of_nonneg_left absorb hn')
  have invoice : extra.Pays h δ τ 0 (R^p*K) := by
    refine ⟨mul_nonneg (pow_nonneg rn _) kn,?_⟩
    simp only [ForcingSeedRate.value,extra,Real.coe_toNNReal _ (mul_nonneg hn' kn),
      Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_right radius kn).trans_eq (mul_right_comm _ _ _)
  have start : source.Pays h δ τ order price := ⟨price0,le_rfl⟩
  have same : R^p*((2:ℝ)^m*(a*price+b*price)*fee/2) = price*(R^p*K) := by
    unfold K
    ring
  rw [same]
  exact start.mul hp dp invoice

variable {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

/-- Apply the elected slot receipt at its original center and anchor.
For an unreserved rectangle one may use loss `p`. If `p*β ≤ η`,
one unit already suffices. Either choice precedes the amplitude. -/
theorem native_harmonic_slot_moments
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (A : ℝ) (c z : X)
    (slot : RegisteredActualSlotMomentBound site par A
      (blockExponent stage+2*par.β) c z) :
    let h := site.amplitude
    let mesh := Real.sqrt (h^(blockExponent stage))
    let d : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let R := 2 * max 1 ((radius+dist z c)/(registeredPrimaryWidth d:ℝ))
    1 ≤ H ∧ (∀ p : ℕ, R^p ≤ (2*H)^p*h^(-((p:ℝ)*par.β))) ∧
    ∀ (p m order : ℕ) (loss : ℝ≥0), (p:ℝ)*par.β ≤ (loss:ℝ)*(par.β+par.η) →
    ∀ (a b fee : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ fee → ∀ source : ForcingSeedRate,
      let price := source.value h site.δ (par.β+par.η) order
      (nativeHarmonicFirstRate source p m H a b fee loss).Pays h site.δ (par.β+par.η) order
        (R^p*((2:ℝ)^m*(a*price+b*price)*fee/2)) := by
  intro h mesh d A₀ factor radius H R
  have large : 1 ≤ H := slot.1
  have paid := native_harmonic_radius_transfer d (radius+dist z c) H h par.β slot.2.2
  refine ⟨large,paid,?_⟩
  intro p m order loss enough a b fee na nb nf source
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have rn : 0 ≤ R := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  exact native_harmonic_moment_payment (order:=order) site.positive site.small dp large rn
    p m (paid p) loss enough a b fee na nb nf source

#print axioms nativeHarmonicFirstRate
#print axioms native_harmonic_moment_payment
#print axioms native_harmonic_slot_moments

end CriticalEmbedding.Convergence
end
