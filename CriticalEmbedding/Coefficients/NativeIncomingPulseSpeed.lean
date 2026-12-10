import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket

/-! The length of the actual incoming pulse in terms of its material
weights and the one occupied angular window. The expression remains
smooth through every inactive weak position. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Set Function Manifold CriticalEmbedding.Phase1
open Installation Installation.PulseWindows Installation.PulsePrimitive
  Installation.PulseWindowAcceleration Installation.FiniteInstallationFamily
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

private def longitudinalMode {k : ℕ} (i : Fin k) (t : ℝ) : ℝ :=
  (-(periodMean (2*Real.pi) (fun s => (profile i s)^2))⁻¹) * (profile i t)^2

/-- Squared pulse length on the complete real angle lift. At a given
angle the supports of two distinct profiles are disjoint. -/
def pulseWeightSquare {k : ℕ} (z : (Fin k → ℝ) × ℝ) : ℝ :=
  1 + ∑ i, ((1+z.1 i*longitudinalMode i z.2)^2+(z.1 i*profile i z.2)^2-1)

theorem pulseWeightSquare_smooth (k : ℕ) :
    ContDiff ℝ ∞ (pulseWeightSquare (k := k)) := by
  apply contDiff_const.add (ContDiff.sum fun i _ => ?_)
  have hp : ContDiff ℝ ∞ (fun z : (Fin k → ℝ) × ℝ => profile i z.2) :=
    (profile_smooth i).comp contDiff_snd
  have hw : ContDiff ℝ ∞ (fun z : (Fin k → ℝ) × ℝ => z.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin k => ℝ) i).comp contDiff_fst
  exact (((contDiff_const.add (hw.mul (contDiff_const.mul (hp.pow 2)))).pow 2).add
    ((hw.mul hp).pow 2)).sub contDiff_const

theorem square_for_profile {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (p : V) (w : Fin k → ℝ) (v : Fin k → V) (t : ℝ)
    (hp : inner ℝ p p=1) (hv : ∀ i,w i≠0 → inner ℝ p (v i)=0 ∧ inner ℝ (v i) (v i)=1) :
    ‖acceleration p w v t‖^2=pulseWeightSquare (w,t) := by
  classical
  by_cases active : ∃ i : Fin k,profile i t ≠ 0
  · obtain ⟨i,hi⟩ := active
    have other (j : Fin k) (hj : j≠i) : profile j t=0 := by
      by_contra h
      exact (Set.disjoint_left.mp (disjoint_tsupport hj))
        (subset_closure (show t ∈ Function.support (profile j) from h))
        (subset_closure (show t ∈ Function.support (profile i) from hi))
    have red : pulseWeightSquare (w,t) = (1+w i*longitudinalMode i t)^2+(w i*profile i t)^2 := by
      unfold pulseWeightSquare
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hj
        simp [longitudinalMode,other j hj]
      · simp
    rw [red,acceleration_of_active_window p w v hi]
    by_cases hwi : w i=0
    · simpa only [hwi, zero_smul, add_zero, zero_mul, one_pow, zero_pow (by decide : 2 ≠ 0)] using
        ((real_inner_self_eq_norm_sq p).symm.trans hp)
    · obtain ⟨orth,unit⟩ := hv i hwi
      have back : inner ℝ (v i) p = 0 := (real_inner_comm p (v i)).trans orth
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        orth,back,hp,unit,longitudinalMode]
      ring
  · have gap (i : Fin k) : profile i t = 0 := not_ne_iff.mp (fun h => active ⟨i,h⟩)
    rw [acceleration_of_no_window p w v gap,← real_inner_self_eq_norm_sq,hp]
    simp [pulseWeightSquare,longitudinalMode,gap]

theorem pulseWeightSquare_periodic {k : ℕ} (w : Fin k → ℝ) :
    Function.Periodic (fun t => pulseWeightSquare (w,t)) (2*Real.pi) := by
  intro t
  simp only [pulseWeightSquare,longitudinalMode,profile_periodic _ t]

section Original

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
  (st : State M N) (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st)

include valid carry in
/-- Holds at every free angle, including both endpoints of an occupied
window, and for every incoming state that carries the original normals. -/
theorem incomingPulse_square (x : M) (t : ℝ) :
    ‖pulseK data cols st (x,t)‖^2 = pulseWeightSquare (fun i => data.weight i x,t) := by
  apply square_for_profile
  · exact (carry.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  · intro i hi
    exact ⟨(carry.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem i x hi)).trans (valid.spare_weak i x hi),
      (carry.inner_eq x _ _ (valid.weak_mem i x hi) (valid.weak_mem i x hi)).trans (valid.weak_inner i x hi)⟩

theorem incomingPulseMark_eq_initial (rp : Scale) (x : M) :
    (incomingPulseMark data cols F st valid carry rp x).val =
      (incomingPulseMark data cols F (start F) valid (start_carries F) rp x).val := by
  let t := (rp:ℝ)⁻¹*data.pulsePhase x
  change ‖pulseK data cols st (x,t)‖ = ‖pulseK data cols (start F) (x,t)‖
  have sq := (incomingPulse_square data cols F st valid carry x t).trans
    (incomingPulse_square data cols F (start F) valid (start_carries F) x t).symm
  nlinarith [norm_nonneg (pulseK data cols st (x,t)),norm_nonneg (pulseK data cols (start F) (x,t))]

/-- A smooth chart of the true pulse speed before substituting the
frequency. Only its actual material weights need regularity. -/
theorem incomingPulseMark_smooth (hw : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (hp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) (rp : Scale) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (incomingPulseMark data cols F st valid carry rp x).val) := by
  let mark (x : M) := (fun i => data.weight i x,(rp:ℝ)⁻¹*data.pulsePhase x)
  have weights : ContMDiff IM 𝓘(ℝ,Fin k → ℝ) ∞ (fun x i => data.weight i x) :=
    contMDiff_pi_module_iff.mpr hw
  have args : ContMDiff IM 𝓘(ℝ,(Fin k → ℝ)×ℝ) ∞ mark :=
    weights.prodMk_space (contMDiff_const.mul hp)
  have sq := (pulseWeightSquare_smooth k).comp_contMDiff args
  have identity (x : M) :
      pulseWeightSquare (mark x)=(incomingPulseMark data cols F st valid carry rp x).val^2 :=
    (incomingPulse_square data cols F st valid carry x _).symm
  have ppos (x : M) : 0<(incomingPulseMark data cols F st valid carry rp x).val :=
    (materialPulseInterval k).1.trans_le (incomingPulseMark data cols F st valid carry rp x).property.1
  have same : (fun x => (incomingPulseMark data cols F st valid carry rp x).val) =
      fun x => Real.sqrt (pulseWeightSquare (mark x)) :=
    funext fun x => by rw [identity,Real.sqrt_sq (ppos x).le]
  rw [same]
  intro x
  have pn : pulseWeightSquare (mark x) ≠ 0 := by rw [identity]; exact pow_ne_zero _ (ppos x).ne'
  exact (Real.contDiffAt_sqrt pn).comp_contMDiffAt
    (f := fun y : M => pulseWeightSquare (mark y)) (x := x) (sq x)

end Original

end CriticalEmbedding.Coefficients.NativeStress
