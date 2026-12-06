import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # The true fast velocity of a masked and transported four-mode primitive

The physical mask, transport and four coefficients need only the requested
finite grade. The one additional derivative belongs to the fixed phase.
-/

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

private abbrev freq (i : Fin 2) : ℤ := (i.val : ℤ) + 1

private def weight (i : Fin 2) : Bool → ℝ → ℝ
  | false, t => Real.cos ((freq i : ℝ) * t) * -((freq i : ℝ)⁻¹)
  | true, t => Real.sin ((freq i : ℝ) * t) * (freq i : ℝ)⁻¹

private def coeff (i : Fin 2) : Bool → Coeff →L[ℝ] F
  | false => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  | true => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

private theorem smooth_weight (i : Fin 2) (b : Bool) : ContDiff ℝ ∞ (weight i b) := by
  cases b <;> unfold weight <;> fun_prop

private theorem periodic_weight (i : Fin 2) (b : Bool) :
    Function.Periodic (weight i b) (2 * Real.pi) := by
  intro t
  cases b
  · simp only [weight, mul_add, Real.cos_add_int_mul_two_pi]
  · simp only [weight, mul_add, Real.sin_add_int_mul_two_pi]

private theorem physical_budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} (c : D) (s r : {a : ℝ // 0<a}) (hsr : (s : ℝ) ≤ (r : ℝ))
    {O S Ω : Set D} (hmap : Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω)
    {f : D → G} {R : ℝ} (h : JetBudget J r Ω ((fun y : D => c+(s : ℝ) • y) '' S) f R) :
    JetBudget J nativeScale O S (fun y => f (c+(s : ℝ) • y)) R := by
  have aff : ContDiff ℝ J (fun y : D => c + (s : ℝ) • y) :=
    contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  refine ⟨h.1.comp aff.contDiffOn hmap, h.2.1, ?_⟩
  intro j hj y hy
  have e := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f c
    (inv_ne_zero s.property.ne') j y
  simp only [inv_inv] at e
  rw [e,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le _)]
  simp only [one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.property.le hsr j) (norm_nonneg _)).trans
    (h.2.2 j hj _ ⟨y, hy, rfl⟩)

private theorem component_budget {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (i : Fin 2) (b : Bool) {u : D → Coeff} {R : ℝ} (hu : JetBudget J nativeScale O S u R) :
    JetBudget J nativeScale O S (fun y => coeff i b (u y)) R := by
  let L := coeff (d := d) i b
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro q
    rw [one_mul]
    cases b
    · exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)
    · exact (norm_le_pi_norm q.1 i).trans (norm_fst_le q)
  change JetBudget J nativeScale O S (L ∘ u) R
  refine ⟨L.contDiff.comp_contDiffOn hu.1, hu.2.1, ?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have e := L.norm_iteratedFDeriv_comp_left (hu.1.contDiffAt (hO.mem_nhds (hSO hy))) hj'
  exact (mul_le_mul_of_nonneg_left (e.trans (mul_le_of_le_one_left (norm_nonneg _) hL))
    (pow_nonneg nativeScale.property.le _)).trans (hu.2.2 j hj y hy)

private theorem slots_congr {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → ℝ} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ y ∈ O, f y = g y) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj y hy
  have near : f =ᶠ[𝓝 y] g := by
    filter_upwards [hO.mem_nhds (hSO hy)] with z hz using he z hz
  rw [(near.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj y hy

/-- The actual rapid angular direction has a uniform native finite-grade
price linear in each of the three independently purchased physical bounds. -/
theorem exists_masked_fourModePrimitive_fast_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ℝ) (c : D) (s rm rT ru : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (rm : ℝ) → (s : ℝ) ≤ (rT : ℝ) → (s : ℝ) ≤ (ru : ℝ) →
      ∀ (O S : Set D) (m : D → ℝ) (T : D → F →L[ℝ] V)
        (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      JetBudget J rm Ω ((fun y : D => c + (s : ℝ) • y) '' S) m M →
      JetBudget J rT Ω ((fun y : D => c + (s : ℝ) • y) '' S) T P →
      JetBudget J ru Ω ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        (m (point y) • T (point y)
          (harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)))
      JetBudget J nativeScale O S fast (H * M * P * R) := by
  classical
  choose A hA bounds using fun (i : Fin 2) (b : Bool) =>
    exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ (weight i b) (smooth_weight i b)
      (by positivity : 2 * Real.pi ≠ 0) (periodic_weight i b) J
  obtain ⟨C, hC, phase⟩ := exists_nativePhase_positive_jet_ceiling φ hK hΩ hKΩ hφ (J+1)
  let E := (2 : ℝ)^J
  let sumA := (A 0 false + A 0 true) + (A 1 false + A 1 true)
  have hE : 0 < E := pow_pos (by norm_num) _
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hSum : 0 < sumA := add_pos (add_pos (hA 0 false) (hA 0 true)) (add_pos (hA 1 false) (hA 1 true))
  let H := E^4 * sumA * C^(J+1)
  refine ⟨H, mul_pos (mul_pos (pow_pos hE _) hSum) (pow_pos hC' _), ?_⟩
  intro M P R c s rm rT ru hs hrm hrT hru O S m T u hO hSO hMap hKMap hm hT hu angle v hv
  let point := fun y : D => c + (s : ℝ) • y
  let θ := fun y : D => angle + nativePhase φ c s y
  let tuple := fun y : D => u (point y)
  let velocity := fun y : D => harmonicPrimitiveVelocity Finset.univ freq (tuple y).1 (tuple y).2 (θ y)
  have hp : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hφp : ContDiffOn ℝ ∞ (nativePhase φ c s) O :=
    (hφ.comp hp.contDiffOn hMap).const_smul (s : ℝ)⁻¹
  have hθ : ContDiffOn ℝ ∞ θ O := contDiffOn_const.add hφp
  have htuple : JetBudget J nativeScale O S tuple R := physical_budget c s ru hru hMap hu
  have term (i : Fin 2) (b : Bool) : JetBudget J nativeScale O S
      (fun y => weight i b (θ y) • coeff i b (tuple y)) (E*A i b*R) := by
    have w : JetBudget J nativeScale O S (fun y => weight i b (θ y)) (A i b) := by
      refine ⟨((smooth_weight i b).comp_contDiffOn hθ).of_le (by simp), (hA i b).le, ?_⟩
      intro j hj y hy
      simpa [nativeScale, θ] using bounds i b angle c s hs y (hKMap hy) j hj
    exact JetBudget.smul hO hSO w (component_budget hO hSO i b htuple)
  have four := JetBudget.add hO hSO
    (JetBudget.add hO hSO (term 0 false) (term 0 true))
    (JetBudget.add hO hSO (term 1 false) (term 1 true))
  have hcost : (E*A 0 false*R + E*A 0 true*R) + (E*A 1 false*R + E*A 1 true*R) = E*sumA*R := by
    dsimp only [sumA]
    ring
  rw [hcost] at four
  have vel : JetBudget J nativeScale O S velocity (E*sumA*R) := by
    have eq : velocity =
        ((fun y => weight 0 false (θ y) • coeff 0 false (tuple y)) +
         (fun y => weight 0 true (θ y) • coeff 0 true (tuple y))) +
        ((fun y => weight 1 false (θ y) • coeff 1 false (tuple y)) +
         (fun y => weight 1 true (θ y) • coeff 1 true (tuple y))) := by
      funext y
      simp [velocity, harmonicPrimitiveVelocity, trigWave, Fin.sum_univ_two, weight, coeff, smul_smul]
    rw [eq]
    exact four
  have hpJet : positiveJets J S (nativePhase φ c s) (C^(J+1)) := by
    refine ⟨pow_nonneg hC'.le _, ?_⟩
    intro j hj y hy
    exact (phase c s hs y (hKMap hy) (j+1) (by omega) (by omega)).trans
      (pow_le_pow_right₀ hC (by omega))
  have cov : JetBudget J nativeScale O S (fun y => fderiv ℝ φ (point y) v) (C^(J+1)) := by
    apply slots_congr hO hSO (first_slot_jets J O S hO hSO (nativePhase φ c s) v hv
      (C^(J+1)) (hφp.of_le (by simp)) hpJet)
    intro y hy
    rw [fderiv_nativePhase φ c s y ((hφ.contDiffAt (hΩ.mem_nhds (hMap hy))).differentiableAt (by simp))]
  have trans := JetBudget.bilinear hO hSO (ContinuousLinearMap.id ℝ (F →L[ℝ] V))
    ContinuousLinearMap.norm_id_le (physical_budget c s rT hrT hMap hT) vel
  have total := JetBudget.smul hO hSO cov
    (JetBudget.smul hO hSO (physical_budget c s rm hrm hMap hm) trans)
  apply JetBudget.le total
  apply le_of_eq
  change E*C^(J+1)*(E*M*(E*P*(E*sumA*R))) = H*M*P*R
  dsimp only [H]
  ring

end CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity
