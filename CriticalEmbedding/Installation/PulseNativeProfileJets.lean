import CriticalEmbedding.Installation.PulseProfileBudget
import CriticalEmbedding.Installation.PeriodicNativeJets

/-! # Actual pulse profiles on the same physical native chart

Only the old physical weighted jets of the held vector, weights, weighted
weak vectors and amplitude are inputs. The phase is the real physical
potential divided by the native width. The two output profiles retain
their common acceleration, angular reading and material point.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation.PulseNativeProfileJets
open PulsePrimitive PulseCompanion PulseProfileBudget NativeAccelerationJets DonorGramJets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}

def nativeFields (p : X → V) (w : Fin m → X → ℝ) (v : Fin m → X → V)
    (a φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) (angle : ℝ) (y : X) : V × ℝ :=
  let x := c+(s:ℝ) • y
  fields ((p x,(fun i => w i x),(fun i => w i x • v i x),a x),angle+nativePhase φ c s y)

omit [FiniteDimensional ℝ V] in
theorem nativeFields_actual (p : X → V) (w : Fin m → X → ℝ) (v : Fin m → X → V)
    (a φ : X → ℝ) (c : X) (s : {r : ℝ // 0 < r}) (angle : ℝ) (y : X) :
    let x := c+(s:ℝ) • y
    let K := PulseWindowAcceleration.acceleration (p x) (fun i => w i x) (fun i => v i x)
    nativeFields p w v a φ c s angle y =
      (a x • twicePrimitive (2*Real.pi) K (angle+nativePhase φ c s y),
        tangentProfile (2*Real.pi) K (a x) (angle+nativePhase φ c s y)) := by
  exact fields_actual _ _ _ _ _

/-- All finite native jets of the literal pair (a L²K,H), before the new
width, the previous width, the physical fields and the angular offset. -/
theorem exists_native_profile_budget (φ : X → ℝ) {K Ω : Set X}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (J : ℕ) (R : ℝ) :
    ∃ H > (0:ℝ), ∀ (c : X) (s r : {t : ℝ // 0 < t}),
      (s:ℝ) ≤ 1 → (s:ℝ) ≤ r → ∀ (O S : Set X), S ⊆ O →
      ∀ (p : X → V) (w : Fin m → X → ℝ) (v : Fin m → X → V) (a : X → ℝ),
      let raw := fun x => (p x,(fun i => w i x),(fun i => w i x • v i x),a x)
      ContDiffOn ℝ ∞ raw Ω →
      (∀ y ∈ O, c+(s:ℝ) • y ∈ K) →
      WeightedJetBound J r ((fun y => c+(s:ℝ) • y) '' S) raw R →
      ∀ angle : ℝ, JetBudget J nativeScale O S (nativeFields p w v a φ c s angle) H := by
  obtain ⟨H,hH,price⟩ := PeriodicNativeJets.exists_native_field_ceiling
    (fields (V := V) (m := m)) fields_smooth (2*Real.pi) (by positivity) fields_periodic
    (closedBall 0 R) (isCompact_closedBall _ _) φ hK hΩ hKΩ hφ J R
  refine ⟨H,hH,?_⟩
  intro c s r hs hsr O S hSO p w v a raw hraw hbuf hb angle
  let point : X → X := fun y => c+(s:ℝ) • y
  have hpt : ContDiff ℝ ∞ point := by dsimp [point]; fun_prop
  have hm : MapsTo point O Ω := fun y hy => hKΩ (hbuf y hy)
  have hmat : ContDiffOn ℝ ∞ (fun y => raw (point y)) O := hraw.comp hpt.contDiffOn hm
  have hphase : ContDiffOn ℝ ∞ (fun y => angle+nativePhase φ c s y) O :=
    contDiffOn_const.add ((hφ.comp hpt.contDiffOn hm).const_smul ((s:ℝ)⁻¹))
  have hreg : ContDiffOn ℝ ∞ (nativeFields p w v a φ c s angle) O :=
    fields_smooth.comp_contDiffOn (hmat.prodMk hphase)
  refine ⟨hreg.of_le (by simp),hH.le,?_⟩
  intro j hj y hy
  have hbuf' : ∀ z ∈ S, point z ∈ K ∧ raw (point z) ∈ closedBall 0 R := by
    intro z hz
    refine ⟨hbuf z (hSO hz),?_⟩
    have hzero := hb.2 0 (Nat.zero_le _) (point z) ⟨z,hz,rfl⟩
    simpa only [mem_closedBall,dist_zero_right,pow_zero,one_mul,norm_iteratedFDeriv_zero] using hzero
  have h := price c s r hs hsr S raw hraw hbuf'
    (fun i hi z hz => hb.2 i hi (point z) ⟨z,hz,rfl⟩) angle y hy j hj
  change (1:ℝ)^j * ‖iteratedFDeriv ℝ j
    (fun z => fields (raw (point z),angle+nativePhase φ c s z)) y‖ ≤ H
  simpa only [one_pow,one_mul] using h

#print axioms nativeFields_actual
#print axioms exists_native_profile_budget

end CriticalEmbedding.Installation.PulseNativeProfileJets
