import CriticalEmbedding.Installation.NativeAccelerationJets
import CriticalEmbedding.NewBatch08.SchwartzPacketJets

/-!
# Physical derivatives of an observation-dependent scalar multiplier

On an open chart buffer, this auxiliary position is defined by multiplying
a supplied centered Schwartz position by a slow scalar evaluated at the
observation point. Its derivatives enter the product before taking the
position or velocity norm. The profile retains its prescribed width and
amplitude. Applying this estimate to a manuscript field requires an upstream
identity identifying that field with the scalar-multiplied position.
TeX 3022–3024 places a cutoff in the integral kernel, while the covector
cutoffs at 2723 and 2787 precede normal reconstruction.
-/

noncomputable section
set_option autoImplicit false
open scoped ContDiff SchwartzMap

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Installation.NativeAccelerationJets

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Multiplication by the scalar at the observation point of the same
physical position, including its original factor of width `d`. -/
def observationPosition (d : ℝ) (p : E) (a : E → ℝ) (f : 𝓢(E,V)) (x : E) : V :=
  a x • centeredPosition d p f x

/-- All position grades through `J` at the observation point. Only the
scalar's slow-scale table is a numerical input. The other factor's price
is calculated from the actual profile. -/
theorem observationMultiplier_position_jet_le {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell A : ℝ} (hd : 0 < d) (hdell : d ≤ ell) (p : E) (a : E → ℝ) (f : 𝓢(E,V))
    (K J : ℕ) (ha : ContDiffOn ℝ J a O)
    (hA : ∀ i ≤ J, ell^i * ‖iteratedFDeriv ℝ i a x‖ ≤ A) (j : ℕ) (hj : j ≤ J) :
    packetWeight d x p ^ K * (d^j * ‖iteratedFDeriv ℝ j (observationPosition d p a f) x‖) ≤
      d * (2^J * A * schwartzPacketPrice K J f) := by
  let r : {s : ℝ // 0 < s} := ⟨d, hd⟩
  let w := packetWeight d x p ^ K
  let B := schwartzPacketPrice K J f
  have hw : 0 < w := pow_pos (packetWeight_pos hd x p) K
  have hS : ({x} : Set E) ⊆ O := Set.singleton_subset_iff.mpr hx
  have hA₀ : 0 ≤ A :=
    (mul_nonneg (pow_nonneg (hd.le.trans hdell) 0) (norm_nonneg _)).trans (hA 0 (Nat.zero_le J))
  have hB₀ : 0 ≤ B :=
    (mul_nonneg hw.le (mul_nonneg (pow_nonneg hd.le 0) (norm_nonneg _))).trans
      (centeredProfile_jet_le hd p x f K J 0 (Nat.zero_le J))
  have hslow : JetBudget J r O {x} a A := by
    refine ⟨ha, hA₀, ?_⟩
    intro i hi y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    change d^i * _ ≤ A
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hdell i) (norm_nonneg _)).trans (hA i hi)
  have hprofile : JetBudget J r O {x} (centeredProfile d p f) (B/w) := by
    refine ⟨(centeredProfile_contDiff d p f J).contDiffOn, div_nonneg hB₀ hw.le, ?_⟩
    intro i hi y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    apply (le_div_iff₀ hw).mpr
    exact (mul_comm _ w).le.trans (centeredProfile_jet_le hd p x f K J i hi)
  have hpos : JetBudget J r O {x} (centeredPosition d p f) (|d| * (B/w)) := by
    change JetBudget J r O {x} (d • centeredProfile d p f) (|d| * (B/w))
    exact JetBudget.const_smul hO hS d hprofile
  have hprod := JetBudget.smul hO hS hslow hpos
  have hgrade := hprod.2.2 j hj x (Set.mem_singleton x)
  change d^j * ‖iteratedFDeriv ℝ j (observationPosition d p a f) x‖ ≤
    2^J * A * (|d| * (B/w)) at hgrade
  change w * _ ≤ d * (2^J * A * B)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hgrade hw.le
    _ = d * (2^J * A * ((B/w)*w)) := by rw [abs_of_pos hd]; ring
    _ = _ := by rw [div_mul_cancel₀ _ hw.ne']

/-- The actual velocity field costs one additional derivative of both
factors. The profile's position width cancels that derivative exactly. -/
theorem observationMultiplier_velocity_jet_le {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell A : ℝ} (hd : 0 < d) (hdell : d ≤ ell) (p : E) (a : E → ℝ) (f : 𝓢(E,V))
    (K k : ℕ) (ha : ContDiffOn ℝ (k+1 : ℕ) a O)
    (hA : ∀ i ≤ k+1, ell^i * ‖iteratedFDeriv ℝ i a x‖ ≤ A) (j : ℕ) (hj : j ≤ k) :
    packetWeight d x p ^ K * (d^j * ‖iteratedFDeriv ℝ j (fderiv ℝ (observationPosition d p a f)) x‖) ≤
      2^(k+1) * A * schwartzPacketPrice K (k+1) f := by
  rw [norm_iteratedFDeriv_fderiv]
  apply (mul_le_mul_iff_right₀ hd).mp
  have h := observationMultiplier_position_jet_le hO hx hd hdell p a f K (k+1) ha hA
    (j+1) (Nat.succ_le_succ hj)
  calc
    _ = packetWeight d x p ^ K *
        (d^(j+1) * ‖iteratedFDeriv ℝ (j+1) (observationPosition d p a f) x‖) := by rw [pow_succ]; ring
    _ ≤ _ := h

/-- The same price in the within-derivative convention for physical metric
pairings. The two velocity fields agree at every point of the open buffer. -/
theorem observationMultiplier_velocityWithin_jet_le {O : Set E} (hO : IsOpen O) {x : E} (hx : x ∈ O)
    {d ell A : ℝ} (hd : 0 < d) (hdell : d ≤ ell) (p : E) (a : E → ℝ) (f : 𝓢(E,V))
    (K k : ℕ) (ha : ContDiffOn ℝ (k+1 : ℕ) a O)
    (hA : ∀ i ≤ k+1, ell^i * ‖iteratedFDeriv ℝ i a x‖ ≤ A) (j : ℕ) (hj : j ≤ k) :
    packetWeight d x p ^ K * (d^j * ‖iteratedFDerivWithin ℝ j
      (fderivWithin ℝ (observationPosition d p a f) O) O x‖) ≤
      2^(k+1) * A * schwartzPacketPrice K (k+1) f := by
  have heq : O.EqOn (fderivWithin ℝ (observationPosition d p a f) O)
      (fderiv ℝ (observationPosition d p a f)) := fun _ hy => fderivWithin_of_isOpen hO hy
  rw [iteratedFDerivWithin_congr heq hx j, iteratedFDerivWithin_of_isOpen j hO hx]
  exact observationMultiplier_velocity_jet_le hO hx hd hdell p a f K k ha hA j hj

#print axioms observationPosition
#print axioms observationMultiplier_position_jet_le
#print axioms observationMultiplier_velocity_jet_le
#print axioms observationMultiplier_velocityWithin_jet_le

end CriticalEmbedding.NewBatch08
