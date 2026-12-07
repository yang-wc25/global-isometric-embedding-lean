import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

/-! # Finite native jets of the actual masked four-mode position

The pointwise size of the primitive supplies the value. Its positive-order
jets are recovered from the true rapid and slow velocities in every fixed
unit direction.
-/

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
open CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity

namespace CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition

variable {n d N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

private local instance transportNorm : NormedAddCommGroup (F →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance transportSpace : NormedSpace ℝ (F →L[ℝ] V) := inferInstance
private local instance slotNorm : NormedAddCommGroup (Fin 2 → F) := inferInstance
private local instance slotSpace : NormedSpace ℝ (Fin 2 → F) := inferInstance
private local instance coeffNorm : NormedAddCommGroup Coeff := inferInstance
private local instance coeffSpace : NormedSpace ℝ Coeff := inferInstance

private abbrev freq (i : Fin 2) : ℤ := (i.val : ℤ) + 1
private def primitive (q : Coeff) (θ : ℝ) := harmonicPrimitive Finset.univ freq q.1 q.2 θ

private theorem primitive_value (q : Coeff) (θ : ℝ) : ‖primitive q θ‖ ≤ 3 * ‖q‖ := by
  have scalar (a : ℝ) (ha : |a| ≤ 1) (i : Fin 2) (z : F) (hz : ‖z‖ ≤ ‖q‖) :
      ‖a • (-((freq i : ℝ)⁻¹ ^ 2) • z)‖ ≤ (freq i : ℝ)⁻¹ ^ 2 * ‖q‖ := by
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg ((freq i : ℝ)⁻¹))]
    exact (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (norm_nonneg z)) ha).trans
      (mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  unfold primitive harmonicPrimitive trigWave
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (∑ i : Fin 2, 2 * ((freq i : ℝ)⁻¹ ^ 2)) * ‖q‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      apply (norm_add_le _ _).trans
      calc
        _ ≤ (freq i : ℝ)⁻¹ ^ 2 * ‖q‖ + (freq i : ℝ)⁻¹ ^ 2 * ‖q‖ :=
          add_le_add (scalar _ (Real.abs_cos_le_one _) i _ ((norm_le_pi_norm q.1 i).trans (norm_fst_le q)))
            (scalar _ (Real.abs_sin_le_one _) i _ ((norm_le_pi_norm q.2 i).trans (norm_snd_le q)))
        _ = _ := by ring
    _ ≤ _ := by
      have weights : (∑ i : Fin 2, 2 * ((freq i : ℝ)⁻¹ ^ 2)) = 5/2 := by
        norm_num [Fin.sum_univ_two, freq]
      rw [weights]
      exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

private theorem lower_grade {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {r : {w : ℝ // 0 < w}} {O S : Set D} {f : D → G} {K : ℝ}
    (h : JetBudget (J+1) r O S f K) : JetBudget J r O S f K :=
  ⟨h.1.of_le (by exact_mod_cast Nat.le_succ J), h.2.1, fun j hj => h.2.2 j (by omega)⟩

private theorem positive_position (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (pos : D → V) (hpos : ContDiffOn ℝ (J+1 : ℕ) pos O) (K : ℝ) (hK : 0 ≤ K)
    (slots : ∀ v : D, ‖v‖ ≤ 1 → JetBudget J nativeScale O S (fun y => fderiv ℝ pos y v) K)
    (j : ℕ) (hj : j ≤ J) (y : D) (hy : y ∈ S) : ‖iteratedFDeriv ℝ (j+1) pos y‖ ≤ K := by
  rw [← norm_iteratedFDeriv_fderiv]
  have hd : ContDiffOn ℝ J (fderiv ℝ pos) O := hpos.fderiv_of_isOpen hO (by simp)
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have localJet := (hd.contDiffAt (hO.mem_nhds (hSO hy))).of_le hj'
  apply ContinuousMultilinearMap.opNorm_le_bound hK
  intro a
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let ev : (D →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have same := congrArg (fun L => L a) (ev.iteratedFDeriv_comp_left localJet le_rfl)
  change (iteratedFDeriv ℝ j (fun z => fderiv ℝ pos z v) y) a =
    ((iteratedFDeriv ℝ j (fderiv ℝ pos) y) a) v at same
  rw [← same]
  have b : ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ pos z v) y‖ ≤ K := by
    simpa [nativeScale] using (slots v hv.le).2.2 j hj y hy
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right b (by positivity))

private theorem composed_position_smooth (j : ℕ) (φ : D → ℝ) (Ω O : Set D)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (m : D → ℝ) (T : D → F →L[ℝ] V) (u : D → Coeff)
    (c : D) (s : {w : ℝ // 0 < w}) (angle : ℝ)
    (hMap : Set.MapsTo (fun y : D => c+(s:ℝ) • y) O Ω)
    (hm : ContDiffOn ℝ j m Ω) (hT : ContDiffOn ℝ j T Ω) (hu : ContDiffOn ℝ j u Ω) :
    let point := fun y : D => c+(s:ℝ) • y
    ContDiffOn ℝ j (fun y => m (point y) • T (point y)
      (primitive (u (point y)) (angle + nativePhase φ c s y))) O := by
  intro point
  have hp : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hpFinite : ContDiffOn ℝ j point O := hp.contDiffOn.of_le (by simp)
  have htup : ContDiffOn ℝ j (u ∘ point) O := hu.comp hpFinite hMap
  have hθ : ContDiffOn ℝ ∞ (fun y => angle + nativePhase φ c s y) O :=
    contDiffOn_const.add ((hφ.comp hp.contDiffOn hMap).const_smul (s : ℝ)⁻¹)
  have profile : ContDiff ℝ j (fun q : Coeff × ℝ => primitive q.1 q.2) := by
    dsimp only [primitive, harmonicPrimitive, trigWave]
    apply ContDiff.sum
    intro i _
    fun_prop
  have hraw := profile.comp_contDiffOn (htup.prodMk (hθ.of_le (by simp : (j:ℕ∞ω)≤∞)))
  exact (hm.comp hpFinite hMap).smul ((hT.comp hpFinite hMap).clm_apply hraw)

private theorem masked_position_value (x : D) (θ : ℝ) (m : D → ℝ)
    (T : D → F →L[ℝ] V) (u : D → Coeff) (M P R : ℝ) (hP : 0 ≤ P)
    (hm : ‖m x‖ ≤ M) (hT : ‖T x‖ ≤ P) (hu : ‖u x‖ ≤ R) :
    ‖m x • T x (primitive (u x) θ)‖ ≤ 3*(M*P*R) := by
  have hWave := (primitive_value (u x) θ).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hImage := ((T x).le_opNorm (primitive (u x) θ)).trans
    (mul_le_mul hT hWave (norm_nonneg _) hP)
  rw [norm_smul]
  calc
    _ ≤ M*(P*(3*R)) := mul_le_mul hm hImage (norm_nonneg _) (le_trans (norm_nonneg _) hm)
    _ = _ := by ring

private theorem position_from_values_and_slots (J : ℕ) (O S : Set D) (hO : IsOpen O)
    (hSO : S ⊆ O) (pos : D → V) (hpos : ContDiffOn ℝ (J+1 : ℕ) pos O)
    (K : ℝ) (hK : 0 ≤ K) (value : ∀ y ∈ S, ‖pos y‖ ≤ K)
    (slots : ∀ v : D, ‖v‖ ≤ 1 → JetBudget J nativeScale O S (fun y => fderiv ℝ pos y v) K) :
    JetBudget (J+1) nativeScale O S pos K := by
  refine ⟨hpos,hK,?_⟩
  intro j hj y hy
  cases j with
  | zero => simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using value y hy
  | succ j =>
    simpa only [nativeScale,one_pow,one_mul] using
      positive_position J O S hO hSO pos hpos K hK slots j (by omega) y hy

/-- The full position, with its physical mask and transport, is bounded
through order J+1 from finite physical budgets of exactly that order. -/
theorem exists_masked_fourModePrimitive_finite_position_budget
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
      ∀ angle : ℝ,
      let k := fun i : Fin 2 => (i.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun y : D => angle + nativePhase φ c s y
      let pos := fun y : D => m (point y) • T (point y)
        (harmonicPrimitive L k (u (point y)).1 (u (point y)).2 (θ y))
      JetBudget (J + 1) nativeScale O S pos (H * M * P * R) := by
  obtain ⟨A,hA,slow⟩ := exists_masked_fourModePrimitive_slow_velocity_budget (d := d) (N := N)
    J φ K Ω hK hΩ hKΩ hφ
  obtain ⟨B,hB,rapid⟩ := exists_masked_fourModePrimitive_fast_velocity_budget (d := d) (N := N)
    J φ K Ω hK hΩ hKΩ hφ
  let H := 3+B+3*A
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H,hH,?_⟩
  intro M P R c s rm rT ru hs hrm hrT hru O S m T u hO hSO hMap hKMap hm hT hu angle
  let point := fun y : D => c + (s : ℝ) • y
  let θ := fun y : D => angle + nativePhase φ c s y
  let tuple := fun y : D => u (point y)
  let pos := fun y : D => m (point y) • T (point y) (primitive (tuple y) (θ y))
  let vel := fun y : D => harmonicPrimitiveVelocity Finset.univ freq (tuple y).1 (tuple y).2 (θ y)
  let fast := fun (v : D) (y : D) => fderiv ℝ φ (point y) v • (m (point y) • T (point y) (vel y))
  let ρ := (s : ℝ)/(rm : ℝ) + (s : ℝ)/(rT : ℝ) + (s : ℝ)/(ru : ℝ)
  let Pw := M*P*R
  have hPw : 0 ≤ Pw := mul_nonneg (mul_nonneg hm.2.1 hT.2.1) hu.2.1
  have hρ : ρ ≤ 3 := by
    dsimp only [ρ]
    linarith [(div_le_one rm.property).mpr hrm, (div_le_one rT.property).mpr hrT,
      (div_le_one ru.property).mpr hru]
  have hpos : ContDiffOn ℝ (J+1 : ℕ) pos O :=
    composed_position_smooth (J+1) φ Ω O hφ m T u c s angle hMap hm.1 hT.1 hu.1
  have slots (v : D) (hv : ‖v‖ ≤ 1) :
      JetBudget J nativeScale O S (fun y => fderiv ℝ pos y v) ((B+3*A)*Pw) := by
    have hfast : JetBudget J nativeScale O S (fast v) (B*M*P*R) :=
      rapid M P R c s rm rT ru hs hrm hrT hru O S m T u hO hSO hMap hKMap
        (lower_grade hm) (lower_grade hT) (lower_grade hu) angle v hv
    let slowField := fun y : D => fderiv ℝ pos y v -
      m (point y) • T (point y) (fderiv ℝ φ (point y) v • vel y)
    have hslow : JetBudget J nativeScale O S slowField (A*M*P*R*ρ) :=
      (slow M P R c s rm rT ru hs hrm hrT hru O S m T u hO hSO hMap hKMap
        hm hT hu angle v hv).2
    have eq : slowField + fast v = fun y => fderiv ℝ pos y v := by
      funext y
      simp only [Pi.add_apply, slowField, fast, map_smul, smul_smul]
      rw [mul_comm (m (point y)) (fderiv ℝ φ (point y) v), sub_add_cancel]
    have sum := JetBudget.add hO hSO hslow hfast
    rw [eq] at sum
    apply JetBudget.le sum
    calc
      A*M*P*R*ρ + B*M*P*R ≤ A*M*P*R*3 + B*M*P*R :=
        add_le_add (mul_le_mul_of_nonneg_left hρ
          (mul_nonneg (mul_nonneg (mul_nonneg hA.le hm.2.1) hT.2.1) hu.2.1)) le_rfl
      _ = _ := by dsimp only [Pw]; ring
  have hH₀ : 3 ≤ H := by dsimp [H]; linarith
  have hH₁ : B+3*A ≤ H := by dsimp [H]; linarith
  have hHcost : H*M*P*R = H*Pw := by dsimp only [Pw]; ring
  change JetBudget (J+1) nativeScale O S pos (H*M*P*R)
  rw [hHcost]
  apply position_from_values_and_slots J O S hO hSO pos hpos (H*Pw) (mul_nonneg hH.le hPw)
  · intro y hy
    exact (masked_position_value (point y) (θ y) m T u M P R hT.2.1
      (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        hm.2.2 0 (Nat.zero_le _) (point y) ⟨y,hy,rfl⟩)
      (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        hT.2.2 0 (Nat.zero_le _) (point y) ⟨y,hy,rfl⟩)
      (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        hu.2.2 0 (Nat.zero_le _) (point y) ⟨y,hy,rfl⟩)).trans
      (mul_le_mul_of_nonneg_right hH₀ hPw)
  · intro v hv
    exact (slots v hv).le (mul_le_mul_of_nonneg_right hH₁ hPw)

end CriticalEmbedding.ThirdBatch07.MaskedFourModeFinitePosition
