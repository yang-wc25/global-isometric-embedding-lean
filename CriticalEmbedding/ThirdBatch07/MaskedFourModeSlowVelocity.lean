import CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

/-! # The material velocity of a masked and transported four-mode row

Each of the three fields is priced at its own physical width. At their
smallest width, the mask and linear transport act directly on the true
four-vector coefficient tuple of the terminal primitive.
-/

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.ThirdBatch07.FourModeSlowVelocity

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
private abbrev Four (a : ℕ) :=
  (Fin 2 → EuclideanSpace ℝ (Fin a)) × (Fin 2 → EuclideanSpace ℝ (Fin a))

private def coeffLinear : (F →L[ℝ] V) →ₗ[ℝ] Four d →ₗ[ℝ] Four N :=
  LinearMap.mk₂ ℝ (fun (T : F →L[ℝ] V) (q : Four d) =>
    ((fun i => T (q.1 i)), (fun i => T (q.2 i))))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun T a b => Prod.ext (funext fun i => T.map_add (a.1 i) (b.1 i))
      (funext fun i => T.map_add (a.2 i) (b.2 i)))
    (fun c T a => Prod.ext (funext fun i => T.map_smul c (a.1 i))
      (funext fun i => T.map_smul c (a.2 i)))

private theorem coeffLinear_bound (T : F →L[ℝ] V) (q : Four d) :
    ‖coeffLinear T q‖ ≤ 1 * ‖T‖ * ‖q‖ := by
  rw [one_mul]
  apply norm_prod_le_iff.mpr
  constructor
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg q))).mpr
    intro i
    exact (T.le_opNorm (q.1 i)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm q.1 i).trans (norm_fst_le q)) (norm_nonneg T))
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg q))).mpr
    intro i
    exact (T.le_opNorm (q.2 i)).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm q.2 i).trans (norm_snd_le q)) (norm_nonneg T))

private def mapCoeff : (F →L[ℝ] V) →L[ℝ] Four d →L[ℝ] Four N :=
  coeffLinear.mkContinuous₂ 1 coeffLinear_bound

private theorem mapCoeff_bound : ‖mapCoeff (d := d) (N := N)‖ ≤ 1 :=
  coeffLinear.mkContinuous₂_norm_le zero_le_one coeffLinear_bound

private abbrev freq (i : Fin 2) : ℤ := (i.val : ℤ) + 1
private def prim (q : Four d) (t : ℝ) := harmonicPrimitive Finset.univ freq q.1 q.2 t
private def vel (q : Four d) (t : ℝ) := harmonicPrimitiveVelocity Finset.univ freq q.1 q.2 t

private theorem prim_map (T : F →L[ℝ] V) (q : Four d) (t : ℝ) :
    prim (mapCoeff T q) t = T (prim q t) := by
  simp [prim, harmonicPrimitive, trigWave, mapCoeff, coeffLinear]

private theorem vel_map (T : F →L[ℝ] V) (q : Four d) (t : ℝ) :
    vel (mapCoeff T q) t = T (vel q t) := by
  simp [vel, harmonicPrimitiveVelocity, trigWave, mapCoeff, coeffLinear]

private theorem prim_smul (c : ℝ) (q : Four d) (t : ℝ) : prim (c • q) t = c • prim q t := by
  simp [prim, harmonicPrimitive, trigWave, Fin.sum_univ_two, smul_add, smul_smul,
    mul_assoc, mul_comm]

private theorem vel_smul (c : ℝ) (q : Four d) (t : ℝ) : vel (c • q) t = c • vel q t := by
  simp [vel, harmonicPrimitiveVelocity, trigWave, Fin.sum_univ_two, smul_add, smul_smul,
    mul_assoc, mul_comm]

private theorem prim_add (a b : Four d) (t : ℝ) : prim (a+b) t = prim a t + prim b t := by
  unfold prim harmonicPrimitive trigWave
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let w : ℝ := -((freq i : ℝ)⁻¹ ^ 2)
  let θ : ℝ := (freq i : ℝ) * t
  change Real.cos θ • (w • (a.1 i + b.1 i)) + Real.sin θ • (w • (a.2 i + b.2 i)) =
    (Real.cos θ • (w • a.1 i) + Real.sin θ • (w • a.2 i)) +
      (Real.cos θ • (w • b.1 i) + Real.sin θ • (w • b.2 i))
  simp only [smul_add]
  exact add_add_add_comm _ _ _ _

private theorem reduce_width {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j : ℕ} {a b : {w : ℝ // 0 < w}} {Ω W : Set D} {f : D → G} {P : ℝ}
    (hab : (a : ℝ) ≤ (b : ℝ)) (h : JetBudget j b Ω W f P) : JetBudget j a Ω W f P := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro l hl x hx
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.property.le hab l)
    (norm_nonneg _)).trans (h.2.2 l hl x hx)

private theorem effective_derivative (m : D → ℝ) (T : D → F →L[ℝ] V) (u : D → Four d)
    (x v : D) (hm : DifferentiableAt ℝ m x) (hT : DifferentiableAt ℝ T x)
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => m y • mapCoeff (T y) (u y)) x v =
      fderiv ℝ m x v • mapCoeff (T x) (u x) +
      m x • mapCoeff (fderiv ℝ T x v) (u x) +
      m x • mapCoeff (T x) (fderiv ℝ u x v) := by
  have inner := mapCoeff.hasFDerivAt_of_bilinear hT.hasFDerivAt hu.hasFDerivAt
  rw [fderiv_fun_smul hm inner.differentiableAt, inner.fderiv]
  change m x • (mapCoeff (T x) (fderiv ℝ u x v) + mapCoeff (fderiv ℝ T x v) (u x)) +
    fderiv ℝ m x v • mapCoeff (T x) (u x) = _
  rw [smul_add]
  abel

/-- The three independently priced physical material derivatives control the
true excess of the masked and transported residual velocity over its rapid part. -/
theorem exists_masked_fourModePrimitive_slow_velocity_budget
    (J : ℕ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ℝ) (c : D) (s rm rT ru : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (rm : ℝ) → (s : ℝ) ≤ (rT : ℝ) → (s : ℝ) ≤ (ru : ℝ) →
      ∀ (O S : Set D) (m : D → ℝ) (T : D → F →L[ℝ] V)
        (u : D → (Fin 2 → F) × (Fin 2 → F)),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      JetBudget (J + 1) rm Ω ((fun y : D => c + (s : ℝ) • y) '' S) m M →
      JetBudget (J + 1) rT Ω ((fun y : D => c + (s : ℝ) • y) '' S) T P →
      JetBudget (J + 1) ru Ω ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ (angle : ℝ) (v : D), ‖v‖ ≤ 1 →
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let row := fun y : D => harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y)
      let fast := fun y : D => (fderiv ℝ φ (point y) v) •
        harmonicPrimitiveVelocity L k (u (point y)).1 (u (point y)).2 (θ y)
      let pos := fun y : D => m (point y) • T (point y) (row y)
      let excess := fun y : D => fderiv ℝ pos y v - m (point y) • T (point y) (fast y)
      (∀ y ∈ O, excess y =
        ((s : ℝ) * fderiv ℝ m (point y) v) • T (point y) (row y) +
        m (point y) • (((s : ℝ) • fderiv ℝ T (point y) v) (row y)) +
        m (point y) • T (point y) ((s : ℝ) • harmonicPrimitive L k
          (fderiv ℝ u (point y) v).1 (fderiv ℝ u (point y) v).2 (θ y))) ∧
        JetBudget J nativeScale O S excess
          (H * M * P * R * ((s : ℝ) / (rm : ℝ) + (s : ℝ) / (rT : ℝ) + (s : ℝ) / (ru : ℝ))) := by
  obtain ⟨B, hB, bounded⟩ := exists_fourModePrimitive_slow_velocity_budget (d := N)
    J φ K Ω hK hΩ hKΩ hφ
  let E := (2 : ℝ)^(J+1)
  have hE : 0 < E := pow_pos (by norm_num) _
  refine ⟨B*E^2, mul_pos hB (pow_pos hE _), ?_⟩
  intro M P R c s rm rT ru hs hsm hsT hsu O S m T u hO hSO hMap hKMap hm hT hu angle v hv
  let point := fun y : D => c + (s : ℝ) • y
  let W := point '' S
  let r : {w : ℝ // 0 < w} :=
    ⟨min (rm : ℝ) (min (rT : ℝ) (ru : ℝ)), lt_min rm.property (lt_min rT.property ru.property)⟩
  have hsr : (s : ℝ) ≤ (r : ℝ) := le_min hsm (le_min hsT hsu)
  have hrm : (r : ℝ) ≤ (rm : ℝ) := min_le_left _ _
  have hrT : (r : ℝ) ≤ (rT : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hru : (r : ℝ) ≤ (ru : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hW : W ⊆ Ω := by
    rintro _ ⟨y,hy,rfl⟩
    exact hMap (hSO hy)
  let uEff := fun x : D => m x • mapCoeff (T x) (u x)
  let price := E*M*(E*P*R)
  have transported := JetBudget.bilinear hΩ hW mapCoeff mapCoeff_bound
    (reduce_width hrT hT) (reduce_width hru hu)
  have hEff : JetBudget (J+1) r Ω W uEff price :=
    JetBudget.smul hΩ hW (reduce_width hrm hm) transported
  let θ := fun y : D => angle + nativePhase φ c s y
  let row := fun y : D => prim (u (point y)) (θ y)
  let fast := fun y : D => fderiv ℝ φ (point y) v • vel (u (point y)) (θ y)
  let pos := fun y : D => m (point y) • T (point y) (row y)
  let excess := fun y : D => fderiv ℝ pos y v - m (point y) • T (point y) (fast y)
  let epos := fun y : D => prim (uEff (point y)) (θ y)
  let eex := fun y : D => fderiv ℝ epos y v - fderiv ℝ φ (point y) v • vel (uEff (point y)) (θ y)
  have actual : epos = pos := funext fun y => by simp only [epos, uEff, prim_smul, prim_map, pos, row]
  have eqEx : eex = excess := by
    funext y
    simp only [eex, excess, actual, uEff, fast, vel_smul, vel_map, map_smul, smul_smul]
    rw [mul_comm (fderiv ℝ φ (point y) v) (m (point y))]
  have result : (∀ y ∈ O, eex y = (s : ℝ) • prim (fderiv ℝ uEff (point y) v) (θ y)) ∧
      JetBudget J nativeScale O S eex (B*((s : ℝ)/(r : ℝ))*price) :=
    bounded price c s r hs hsr O S uEff hO hSO hMap hKMap hEff.1 hEff.2 angle v hv
  rw [eqEx] at result
  change (∀ y ∈ O, excess y = _) ∧ JetBudget J nativeScale O S excess _
  constructor
  · intro y hy
    have nbd := hΩ.mem_nhds (hMap hy)
    have material := effective_derivative m T u (point y) v
      ((hm.1.contDiffAt nbd).differentiableAt (by simp))
      ((hT.1.contDiffAt nbd).differentiableAt (by simp))
      ((hu.1.contDiffAt nbd).differentiableAt (by simp))
    rw [result.1 y hy]
    change (s : ℝ) • prim (fderiv ℝ (fun x => m x • mapCoeff (T x) (u x)) (point y) v) (θ y) =
      ((s : ℝ) * fderiv ℝ m (point y) v) • T (point y) (prim (u (point y)) (θ y)) +
      m (point y) • (((s : ℝ) • fderiv ℝ T (point y) v) (prim (u (point y)) (θ y))) +
      m (point y) • T (point y) ((s : ℝ) • prim (fderiv ℝ u (point y) v) (θ y))
    simp only [material, prim_add, prim_smul, prim_map, smul_add, smul_apply,
      map_smul, smul_smul]
    rw [mul_comm (s : ℝ) (m (point y))]
  · have dm := div_nonneg s.property.le rm.property.le
    have dT := div_nonneg s.property.le rT.property.le
    have du := div_nonneg s.property.le ru.property.le
    have ratio : (s : ℝ)/(r : ℝ) ≤ (s : ℝ)/(rm : ℝ) + (s : ℝ)/(rT : ℝ) + (s : ℝ)/(ru : ℝ) := by
      change (s : ℝ)/min (rm : ℝ) (min (rT : ℝ) (ru : ℝ)) ≤ _
      rcases le_total (rm : ℝ) (min (rT : ℝ) (ru : ℝ)) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        rcases le_total (rT : ℝ) (ru : ℝ) with h' | h'
        · rw [min_eq_left h']
          linarith
        · rw [min_eq_right h']
          linarith
    apply JetBudget.le result.2
    calc
      B*((s : ℝ)/(r : ℝ))*price = (B*E^2*M*P*R)*((s : ℝ)/(r : ℝ)) := by
        dsimp only [price]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ratio
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB.le (sq_nonneg E)) hm.2.1) hT.2.1) hu.2.1)

end CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
