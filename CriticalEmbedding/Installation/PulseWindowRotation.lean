import CriticalEmbedding.Installation.PulseRotation

/-! # The rotation of the actual spare pulse

The numerical class is fixed by the finite angular menu. Material
weak vectors can be extended arbitrarily off their weighted supports:
joint smoothness only uses the weighted weak vector fields.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Installation.PulseWindowRotation
open PulseRotation PulseWindowAcceleration PulseWindows PulsePrimitive

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- The direction of the physical acceleration. -/
def unitDirection (v : V) : V := ‖v‖⁻¹ • v

theorem norm_unitDirection {v : V} (hv : v ≠ 0) : ‖unitDirection v‖ = 1 := by
  rw [unitDirection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem unitDirection_contDiffAt {v : X → V} {x : X} {n : ℕ∞ω}
    (hv : ContDiffAt ℝ n v x) (hne : v x ≠ 0) :
    ContDiffAt ℝ n (fun y => unitDirection (v y)) x :=
  ((hv.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hv

/-- Only the weighted transverse vectors must extend smoothly. -/
theorem acceleration_contDiffAt_weighted {p : X → V} {w : Fin m → X → ℝ} {v : Fin m → X → V}
    {θ : X → ℝ} {x : X} {n : ℕ∞} (hp : ContDiffAt ℝ n p x) (hθ : ContDiffAt ℝ n θ x)
    (hw : ∀ i, ContDiffAt ℝ n (w i) x)
    (hv : ∀ i, ContDiffAt ℝ n (fun y => w i y • v i y) x) :
    ContDiffAt ℝ n (fun y => acceleration (p y) (fun i => w i y) (fun i => v i y) (θ y)) x := by
  let d (i : Fin m) := -(periodMean (2*Real.pi) (fun t => (profile i t)^2))⁻¹
  let a (i : Fin m) (y : X) := profile i (θ y)
  have ha (i : Fin m) : ContDiffAt ℝ n (a i) x := by
    exact ((profile_smooth i).of_le (WithTop.coe_le_coe.mpr le_top : (n : ℕ∞ω) ≤ ∞)).contDiffAt.comp x hθ
  have hs (i : Fin m) : ContDiffAt ℝ n (fun y =>
      ((w i y*(d i*(a i y)^2)) • p y + a i y • (w i y • v i y))) x :=
    ((hw i |>.mul (contDiffAt_const.mul ((ha i).pow 2))).smul hp).add ((ha i).smul (hv i))
  convert hp.add (ContDiffAt.sum (s := Finset.univ) (fun i _ => hs i)) using 1
  funext y
  unfold acceleration
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change w i y • ((d i*(a i y)^2) • p y + a i y • v i y) = _
  simp only [smul_add,smul_smul]
  rw [mul_comm (w i y) (a i y)]

/-- Isometric inclusions of the local fibre intertwine the actual window
rotations, including on a transverse vector that was chosen independently. -/
theorem actual_window_rotation_natural {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (J : V →ₗᵢ[ℝ] F) (p : V) (w : Fin m → ℝ) (v : Fin m → V) (θ : ℝ) (z : V) :
    J (rotation p (unitDirection (acceleration p w v θ)) z) =
      rotation (J p) (unitDirection (acceleration (J p) w (fun i => J (v i)) θ)) (J z) := by
  have hK : J (acceleration p w v θ) = acceleration (J p) w (fun i => J (v i)) θ := by
    unfold acceleration
    rw [map_add,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change J (w i • (_ • p + profile i θ • v i)) = w i • (_ • J p + profile i θ • J (v i))
    simp
  have hk : J (unitDirection (acceleration p w v θ)) =
      unitDirection (acceleration (J p) w (fun i => J (v i)) θ) := by
    simp only [unitDirection,← hK,map_smul,J.norm_map]
  let k := unitDirection (acceleration p w v θ)
  rw [← hk]
  change J (rotation p k z) = rotation (J p) (J k) (J z)
  have hD (x : V) : J (skew p k x) = skew (J p) (J k) (J x) := by
    simp [skew,J.inner_map_map]
  simp only [rotation,add_apply,ContinuousLinearMap.id_apply,
    smul_apply,ContinuousLinearMap.comp_apply,map_add,map_smul,J.inner_map_map]
  rw [hD,hD,hD]

/-- A single pair of positive reserves works in every material chart and fibre
for the actual changing acceleration. The smoothness is in operator norm.
The displayed operator is the equivalence carrying the whole old complement
onto the new complement. -/
theorem exists_uniform_window_rotation (m : ℕ) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ),
    ∀ (X V : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (p : X → V) (w : Fin m → X → ℝ) (v : Fin m → X → V) (θ : X → ℝ) (x : X)
      (n : ℕ∞), ContDiffAt ℝ n p x → ContDiffAt ℝ n θ x →
      (∀ i, ContDiffAt ℝ n (w i) x) →
      (∀ i, ContDiffAt ℝ n (fun y => w i y • v i y) x) →
      inner ℝ (p x) (p x) = 1 → (∀ i, |w i x| ≤ 1) →
      (∀ i, w i x ≠ 0 → inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
      let K (y : X) := acceleration (p y) (fun i => w i y) (fun i => v i y) (θ y)
      let k (y : X) := unitDirection (K y)
      c ≤ ‖K x‖ ∧ η ≤ 1 + inner ℝ (p x) (k x) ∧
      ContDiffAt ℝ n (fun y => rotation (p y) (k y)) x ∧
      rotation (p x) (k x) = (lineRotation (p x) (k x)).toContinuousLinearEquiv.toContinuousLinearMap ∧
      rotation (p x) (k x) (p x) = k x ∧
      (rotation (p x) (k x)) '' ((ℝ ∙ (p x))ᗮ : Set V) = ((ℝ ∙ (k x))ᗮ : Set V) := by
  obtain ⟨c,hc,_,_,η,hη,h⟩ := PulseWindowReserve.exists_uniform_reserves m
  refine ⟨c,hc,η,hη,?_⟩
  intro X V _ _ _ _ p w v θ x n hp hθ hw hv hu hws hvs K k
  obtain ⟨hgap,_,hden⟩ := h V (p x) (fun i => w i x) (fun i => v i x) hu hws hvs (θ x)
  have hK : c ≤ ‖K x‖ := by simpa [K] using hgap 0 le_rfl
  have hne := norm_pos_iff.mp (hc.trans_le hK)
  have hq : η ≤ 1+inner ℝ (p x) (k x) := by
    simpa only [k,unitDirection,real_inner_smul_right,div_eq_inv_mul,K] using hden
  have hq' := (hη.trans_le hq).ne'
  have hpn : ‖p x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith [norm_nonneg (p x)]
  have hkn := norm_unitDirection hne
  refine ⟨hK,hq,?_,rotation_eq_lineRotation _ _ hpn hkn hq',
    rotation_sends_held _ _ hpn hkn hq',rotation_image_orthogonal _ _ hpn hkn hq'⟩
  exact rotation_contDiffAt hp (unitDirection_contDiffAt
    (acceleration_contDiffAt_weighted hp hθ hw hv) hne) hq'

#print axioms norm_unitDirection
#print axioms unitDirection_contDiffAt
#print axioms acceleration_contDiffAt_weighted
#print axioms actual_window_rotation_natural
#print axioms exists_uniform_window_rotation
end CriticalEmbedding.Installation.PulseWindowRotation
