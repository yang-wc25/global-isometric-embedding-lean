import CriticalEmbedding.Installation.FourierMeanDebit
import CriticalEmbedding.Installation.NativeAccelerationJets

/-! # Native velocity of a variable four-mode primitive

The frozen-coefficient angular derivative and the derivative of the physical
coefficients are evaluated at the same material point and angle.
-/

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

variable {n d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

private abbrev freq (i : Fin 2) : ℤ := (i.val : ℤ) + 1

private def readMode (i : Fin 2) : Bool → Coeff →L[ℝ] F
  | false => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  | true => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private def wave (i : Fin 2) : Bool → ℝ → ℝ
  | false, t => Real.cos ((freq i : ℝ) * t) * -((freq i : ℝ)⁻¹ ^ 2)
  | true, t => Real.sin ((freq i : ℝ) * t) * -((freq i : ℝ)⁻¹ ^ 2)

private def primitiveOp (t : ℝ) : Coeff →L[ℝ] F :=
  ∑ i : Fin 2, (wave i false t • readMode i false + wave i true t • readMode i true)

private theorem primitiveOp_apply (t : ℝ) (q : Coeff) :
    primitiveOp t q = harmonicPrimitive Finset.univ freq q.1 q.2 t := by
  simp [primitiveOp, wave, readMode, harmonicPrimitive, trigWave, smul_smul]

private theorem smooth_wave (i : Fin 2) (b : Bool) : ContDiff ℝ ∞ (wave i b) := by
  cases b <;> unfold wave <;> fun_prop

private theorem periodic_wave (i : Fin 2) (b : Bool) :
    Function.Periodic (wave i b) (2 * Real.pi) := by
  intro t
  cases b <;> simp only [wave, mul_add, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem smooth_primitiveOp : ContDiff ℝ ∞ (primitiveOp (d := d)) := by
  unfold primitiveOp
  apply ContDiff.sum
  intro i _
  exact ((smooth_wave i false).smul contDiff_const).add ((smooth_wave i true).smul contDiff_const)

private theorem split_velocity (θ : D → ℝ) (g : D → Coeff) (y v : D)
    (hθ : DifferentiableAt ℝ θ y) (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => primitiveOp (θ z) (g z)) y v -
      fderiv ℝ θ y v • harmonicPrimitiveVelocity Finset.univ freq (g y).1 (g y).2 (θ y) =
        primitiveOp (θ y) (fderiv ℝ g y v) := by
  let op (z : D) := primitiveOp (d := d) (θ z)
  have hop : DifferentiableAt ℝ op y := ((smooth_primitiveOp (d := d)).differentiable (by simp) (θ y)).comp y hθ
  have hfixed : (fun z => op z (g y)) =
      (harmonicPrimitive Finset.univ freq (g y).1 (g y).2) ∘ θ :=
    funext fun z => primitiveOp_apply (θ z) (g y)
  have hangle := (harmonicPrimitive_hasDerivAt Finset.univ freq (g y).1 (g y).2
    (fun i _ => by dsimp [freq]; omega) (θ y)).hasFDerivAt.comp y hθ.hasFDerivAt
  have angular : fderiv ℝ op y v (g y) =
      fderiv ℝ θ y v • harmonicPrimitiveVelocity Finset.univ freq (g y).1 (g y).2 (θ y) := by
    calc
      _ = fderiv ℝ (fun z => op z (g y)) y v := by
        rw [(hop.hasFDerivAt.clm_apply (hasFDerivAt_const (g y) y)).fderiv]
        simp
      _ = _ := by rw [hfixed, hangle.fderiv]; rfl
  change fderiv ℝ (fun z => op z (g z)) y v - _ = op y _
  rw [(hop.hasFDerivAt.clm_apply hg.hasFDerivAt).fderiv]
  change op y (fderiv ℝ g y v) + fderiv ℝ op y v (g y) - _ = _
  rw [angular, add_sub_cancel_right]

private theorem readMode_budget {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (i : Fin 2) (b : Bool) {g : D → Coeff} {M : ℝ} (h : JetBudget J nativeScale O S g M) :
    JetBudget J nativeScale O S (fun y => readMode i b (g y)) M := by
  let L := readMode (d := d) i b
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro q
    rw [one_mul]
    cases b
    · exact (norm_le_pi_norm q.1 i).trans (norm_fst_le q)
    · exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)
  change JetBudget J nativeScale O S (L ∘ g) M
  refine ⟨L.contDiff.comp_contDiffOn h.1, h.2.1, ?_⟩
  intro j hj y hy
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have bound := L.norm_iteratedFDeriv_comp_left (h.1.contDiffAt (hO.mem_nhds (hSO hy))) hj'
  have bs := bound.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  exact (mul_le_mul_of_nonneg_left bs (pow_nonneg nativeScale.property.le _)).trans (h.2.2 j hj y hy)

/-- After removal of the genuine rapid angular velocity, the four varying
physical coefficients pay a single native-to-previous width ratio. -/
theorem exists_fourModePrimitive_slow_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (R : ℝ) (c : D) (s r : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (r : ℝ) →
      ∀ (O S : Set D) (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      ContDiffOn ℝ (J + 1 : ℕ) u Ω →
      WeightedJetBound (J + 1) r ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let pos := fun y : D => harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y)
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)
      let excess := fun y : D => fderiv ℝ pos y v - fast y
      (∀ y ∈ O, excess y = (s : ℝ) • harmonicPrimitive L k
        (fderiv ℝ u (point y) v).1 (fderiv ℝ u (point y) v).2 (θ y)) ∧
        JetBudget J nativeScale O S excess (H * ((s : ℝ) / (r : ℝ)) * R) := by
  classical
  choose M hM bound using fun (i : Fin 2) (b : Bool) =>
    exists_native_periodic_profile_jet_bound φ hK hΩ hKΩ hφ (wave i b) (smooth_wave i b)
      (by positivity : 2 * Real.pi ≠ 0) (periodic_wave i b) J
  let H := (2 : ℝ)^J * ((M 0 false + M 0 true) + (M 1 false + M 1 true))
  refine ⟨H, mul_pos (pow_pos (by norm_num) J)
    (add_pos (add_pos (hM 0 false) (hM 0 true)) (add_pos (hM 1 false) (hM 1 true))), ?_⟩
  intro R c s r hs hr O S u hO hSO hMap hKMap hu bu angle v hv
  let point := fun y : D => c + (s : ℝ) • y
  let g := fun y : D => u (point y)
  let θ := fun y : D => angle + nativePhase φ c s y
  let pos := fun y : D => harmonicPrimitive Finset.univ freq (g y).1 (g y).2 (θ y)
  let fast := fun y : D => fderiv ℝ φ (point y) v •
    harmonicPrimitiveVelocity Finset.univ freq (g y).1 (g y).2 (θ y)
  let excess := fun y : D => fderiv ℝ pos y v - fast y
  change (∀ y ∈ O, excess y = _) ∧ JetBudget J nativeScale O S excess (H * _ * R)
  have hp : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hg : ContDiffOn ℝ (J+1 : ℕ) g O := hu.comp (hp.contDiffOn.of_le (by simp)) hMap
  have hθ : ContDiffOn ℝ ∞ θ O :=
    contDiffOn_const.add ((hφ.comp hp.contDiffOn hMap).const_smul (s : ℝ)⁻¹)
  let du := fun y : D => fderiv ℝ g y v
  have he (y : D) (hy : y ∈ O) : excess y = primitiveOp (θ y) (du y) := by
    have hφy := (hφ.contDiffAt (hΩ.mem_nhds (hMap hy))).differentiableAt (by simp)
    have hθy : fderiv ℝ θ y = fderiv ℝ φ (point y) := by
      rw [show fderiv ℝ θ y = fderiv ℝ (nativePhase φ c s) y from fderiv_const_add angle]
      exact fderiv_nativePhase φ c s y hφy
    have hpos : pos = fun z => primitiveOp (θ z) (g z) :=
      funext fun z => (primitiveOp_apply (θ z) (g z)).symm
    have split := split_velocity θ g y v
      ((hθ.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))
    simpa only [excess, fast, du, hpos, hθy] using split
  constructor
  · intro y hy
    have hu' := (hu.contDiffAt (hΩ.mem_nhds (hMap hy))).differentiableAt (by simp)
    have hd := hu'.hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul (s : ℝ)).const_add c)
    have dval : du y = (s : ℝ) • fderiv ℝ u (point y) v := by
      change fderiv ℝ (fun z : D => u (c + (s : ℝ) • z)) y v = _
      rw [show fderiv ℝ (fun z : D => u (c + (s : ℝ) • z)) y = _ from hd.fderiv]
      simp [point]
    rw [he y hy, dval, map_smul, primitiveOp_apply]
  · let P := ((s : ℝ)/(r : ℝ))*R
    have old := previous_width_positiveJets J S u c s r hr R bu.1
      (fun j hj y hy => bu.2 (j+1) (by omega) (point y) ⟨y, hy, rfl⟩)
    have hd : JetBudget J nativeScale O S du P :=
      first_slot_jets J O S hO hSO g v hv P hg old
    have term (i : Fin 2) (b : Bool) : JetBudget J nativeScale O S
        (fun y => wave i b (θ y) • readMode i b (du y)) ((2 : ℝ)^J*M i b*P) := by
      have hW : JetBudget J nativeScale O S (fun y => wave i b (θ y)) (M i b) := by
        refine ⟨((smooth_wave i b).comp_contDiffOn hθ).of_le (by simp), (hM i b).le, ?_⟩
        intro j hj y hy
        simpa [nativeScale, θ] using bound i b angle c s hs y (hKMap hy) j hj
      exact JetBudget.smul hO hSO hW (readMode_budget hO hSO i b hd)
    have packet := JetBudget.add hO hSO
      (JetBudget.add hO hSO (term 0 false) (term 0 true))
      (JetBudget.add hO hSO (term 1 false) (term 1 true))
    have cost : ((2 : ℝ)^J*M 0 false*P + 2^J*M 0 true*P) +
        (2^J*M 1 false*P + 2^J*M 1 true*P) = H*((s : ℝ)/(r : ℝ))*R := by
      dsimp only [H,P]
      ring
    rw [cost] at packet
    let parts := fun y : D => (wave 0 false (θ y) • readMode 0 false (du y) +
      wave 0 true (θ y) • readMode 0 true (du y)) + (wave 1 false (θ y) • readMode 1 false (du y) +
      wave 1 true (θ y) • readMode 1 true (du y))
    change JetBudget J nativeScale O S parts _ at packet
    have eqParts (y : D) (hy : y ∈ O) : excess y = parts y := by
      simpa [parts, primitiveOp, Fin.sum_univ_two] using he y hy
    refine ⟨packet.1.congr eqParts, packet.2.1, ?_⟩
    intro j hj y hy
    have eqNear : excess =ᶠ[𝓝 y] parts := by
      filter_upwards [hO.mem_nhds (hSO hy)] with x hx using eqParts x hx
    rw [(eqNear.iteratedFDeriv ℝ j).eq_of_nhds]
    exact packet.2.2 j hj y hy

end CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity
