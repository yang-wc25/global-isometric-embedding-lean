import CriticalEmbedding.NewBatch05.BundleTransport

/-! # Joining two unit sections through an auxiliary section

A continuous unit section avoiding the two endpoint antipodes yields a path
in every fiber. The same two steps give a global action on the total space.
-/

noncomputable section
open Bundle
open scoped Topology unitInterval

namespace CriticalEmbedding.NewBatch05
open Installation.PulseRotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def chord (t : ℝ) (p k : V) : V := (1-t) • p + t • k

@[simp] private theorem chord_zero (p k : V) : chord 0 p k = p := by simp [chord]
@[simp] private theorem chord_one (p k : V) : chord 1 p k = k := by simp [chord]

private theorem chord_ne_zero (p k : V) (hp : ‖p‖ = 1) (hk : ‖k‖ = 1)
    (ha : k ≠ -p) (t : ℝ) : chord t p k ≠ 0 := by
  have h : inner ℝ (p+k) (chord t p k) = 1 + inner ℝ p k := by
    simp only [chord, inner_add_right, real_inner_smul_right, inner_add_left,
      inner_self_eq_one_of_norm_eq_one hp, inner_self_eq_one_of_norm_eq_one hk,
      real_inner_comm k p]
    ring
  intro hz
  rw [hz, inner_zero_right] at h
  exact (denominator_pos p k hp hk ha).ne' h.symm

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

omit [IsContinuousRiemannianBundle F E] in
private theorem continuous_bundle_chord {X : Type*} [TopologicalSpace X] {b : X → B}
    {p k : (x : X) → E (b x)} {t : X → ℝ} (ht : Continuous t)
    (hp : Continuous (fun x => TotalSpace.mk' F (b x) (p x)))
    (hk : Continuous (fun x => TotalSpace.mk' F (b x) (k x))) :
    Continuous (fun x => TotalSpace.mk' F (b x) (chord (t x) (p x) (k x))) :=
  continuous_bundle_add (continuous_bundle_smul (continuous_const.sub ht) hp)
    (continuous_bundle_smul ht hk)

/-- The first half follows the normalized chord from `p` to `q`, and the
second half follows the normalized chord from `q` to `k`. No compactness
hypothesis on the base is needed. -/
theorem exists_two_chord_homotopy (p q k : (b : B) → E b)
    (hp : Continuous (fun b => TotalSpace.mk' F b (p b)))
    (hq : Continuous (fun b => TotalSpace.mk' F b (q b)))
    (hk : Continuous (fun b => TotalSpace.mk' F b (k b)))
    (hpu : ∀ b, ‖p b‖ = 1) (hqu : ∀ b, ‖q b‖ = 1) (hku : ∀ b, ‖k b‖ = 1)
    (hpq : ∀ b, q b ≠ -p b) (hqk : ∀ b, k b ≠ -q b) :
    ∃ H : I → (b : B) → E b,
      Continuous (fun z : I × B => TotalSpace.mk' F z.2 (H z.1 z.2)) ∧
      (∀ t b, ‖H t b‖ = 1) ∧ H 0 = p ∧ H (⟨1/2, by constructor <;> norm_num⟩ : I) = q ∧ H 1 = k := by
  let a (t : I) : ℝ := min (2*(t : ℝ)) 1
  let c (t : I) : ℝ := max (2*(t : ℝ)-1) 0
  let v (t : I) (b : B) := chord (c t) (chord (a t) (p b) (q b)) (k b)
  have hv (t : I) (b : B) : v t b ≠ 0 := by
    by_cases h : 2*(t : ℝ) ≤ 1
    · simpa only [v, c, max_eq_right (sub_nonpos.mpr h), chord_zero] using
        chord_ne_zero _ _ (hpu b) (hqu b) (hpq b) (a t)
    · simpa only [v, a, min_eq_right (le_of_not_ge h), chord_one] using
        chord_ne_zero _ _ (hqu b) (hku b) (hqk b) (c t)
  have ha : Continuous (fun z : I × B => a z.1) := by dsimp [a]; fun_prop
  have hc : Continuous (fun z : I × B => c z.1) := by dsimp [c]; fun_prop
  have hvcont : Continuous (fun z : I × B => TotalSpace.mk' F z.2 (v z.1 z.2)) :=
    continuous_bundle_chord hc
      (continuous_bundle_chord ha (hp.comp continuous_snd) (hq.comp continuous_snd))
      (hk.comp continuous_snd)
  have hnorm : Continuous (fun z : I × B => ‖v z.1 z.2‖) := by
    simp only [norm_eq_sqrt_real_inner]
    exact (hvcont.inner_bundle hvcont).sqrt
  refine ⟨fun t b => ‖v t b‖⁻¹ • v t b,
    continuous_bundle_smul (hnorm.inv₀ (fun z => norm_ne_zero_iff.mpr (hv z.1 z.2))) hvcont,
    fun t b => norm_smul_inv_norm (𝕜 := ℝ) (hv t b), ?_, ?_, ?_⟩
  · funext b
    simp [v, a, c, hpu]
  · funext b
    norm_num [v, a, c, hqu]
  · funext b
    norm_num [v, a, c, hku]

/-- The two chosen steps give continuous inverse actions on the whole total
space and an isometry of each pair of true perpendicular spaces. -/
theorem exists_two_step_transport (p q k : (b : B) → E b)
    (hp : Continuous (fun b => TotalSpace.mk' F b (p b)))
    (hq : Continuous (fun b => TotalSpace.mk' F b (q b)))
    (hk : Continuous (fun b => TotalSpace.mk' F b (k b)))
    (hpu : ∀ b, ‖p b‖ = 1) (hqu : ∀ b, ‖q b‖ = 1) (hku : ∀ b, ‖k b‖ = 1)
    (hpq : ∀ b, q b ≠ -p b) (hqk : ∀ b, k b ≠ -q b) :
    ∃ Q : (b : B) → E b ≃ₗᵢ[ℝ] E b,
      (∀ b, Q b (p b) = k b) ∧
      Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj ((Q z.proj).symm z.snd)) ∧
      ∀ b, ∃ A : (ℝ ∙ p b)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ k b)ᗮ, ∀ x, (A x : E b) = Q b (x : E b) := by
  let u : ℕ → (b : B) → E b := fun j => match j with
    | 0 => p
    | 1 => q
    | _ + 2 => k
  have hu (j : ℕ) : Continuous (fun b => TotalSpace.mk' F b (u j b)) := by
    rcases j with _ | (_ | j)
    · exact hp
    · exact hq
    · exact hk
  have un (j : ℕ) (b : B) : ‖u j b‖ = 1 := by
    rcases j with _ | (_ | j)
    · exact hpu b
    · exact hqu b
    · exact hku b
  have hd (j : ℕ) (hj : j < 2) (b : B) : 1 + inner ℝ (u j b) (u (j+1) b) ≠ 0 := by
    interval_cases j
    · exact (denominator_pos _ _ (hpu b) (hqu b) (hpq b)).ne'
    · exact (denominator_pos _ _ (hqu b) (hku b) (hqk b)).ne'
  let Q (b : B) := finiteTransport (fun j => u j b) 2
  have hQ (b : B) : Q b (p b) = k b :=
    finiteTransport_sends (fun j => u j b) 2 (fun j _ => un j b) (fun j hj => hd j hj b)
  refine ⟨Q, hQ, (finiteBundleTransport u 2 hu un hd).continuous_toFun,
    (finiteBundleTransport u 2 hu un hd).continuous_invFun, ?_⟩
  intro b
  exact ⟨perpendicularEquiv (Q b) (hQ b), fun _ => rfl⟩

end CriticalEmbedding.NewBatch05
