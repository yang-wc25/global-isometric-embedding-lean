import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.ThirdBatch07.MaskedFourModeFastVelocity
import CriticalEmbedding.Installation.SlowRadius
import CriticalEmbedding.Installation.NativeCircleTensor

/-! # Spatial Gram of a finite packet of residual rows

Compare the actual native positional derivative with the sum of the rapid
rank-one operators formed from the same phases, masks and transported waves.
-/

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
namespace CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram
variable {n d N : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

set_option synthInstance.maxHeartbeats 100000
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

private theorem lower_grade {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {r : {w : ℝ // 0 < w}} {O S : Set D} {f : D → G} {K : ℝ}
    (h : JetBudget (J+1) r O S f K) : JetBudget J r O S f K := by
  exact ⟨h.1.of_le (by simp), h.2.1, fun j hj => h.2.2 j (by omega)⟩

private theorem sum_budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    (I : Finset ι) (f : ι → D → G) (K : ι → ℝ)
    (h : ∀ i ∈ I, JetBudget J nativeScale O S (f i) (K i)) :
    JetBudget J nativeScale O S (fun y => ∑ i ∈ I, f i y) (∑ i ∈ I, K i) := by
  refine ⟨ContDiffOn.sum (fun i hi => (h i hi).1), Finset.sum_nonneg (fun i hi => (h i hi).2.1), ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((h i hi).1.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj')]
  simp only [one_pow, one_mul]
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun i hi => by simpa [nativeScale] using (h i hi).2.2 j hj x hx

private theorem budget_on {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → ℝ} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ x ∈ O, f x = g x) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj x hx
  have near : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy using he y hy
  rw [(near.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

private theorem wave_smooth (j : ℕ) (L : Finset (Fin 2)) (k : Fin 2 → ℤ) :
    ContDiff ℝ j (fun q : Coeff × ℝ => harmonicPrimitive L k q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ j (fun q : Coeff × ℝ => harmonicPrimitiveVelocity L k q.1.1 q.1.2 q.2) := by
  constructor <;> dsimp only [harmonicPrimitive, harmonicPrimitiveVelocity, trigWave]
  all_goals
    apply ContDiff.sum
    intro i _
    fun_prop

private theorem form_smooth {J : ℕ} {O : Set D} {L : D → D →L[ℝ] V}
    (hL : ContDiffOn ℝ J L O) : ContDiffOn ℝ J (fun y => nativeChartGramForm (L y)) O := by
  let T : (D →L[ℝ] V) →L[ℝ] V →L[ℝ] D →L[ℝ] ℝ := ContinuousLinearMap.toSesqForm
  exact (T.contDiff.comp_contDiffOn hL).clm_comp hL

/-- The Gram of the full spatial derivative of the finite residual packet differs
from the Gram of its rapid rank-one operators by a single ratio of native to
older width. The two Grams retain overlaps and all ordered row pairs. -/
theorem exists_residual_packet_fast_gram_comparison
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ H > (0 : ℝ), ∀ (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ) / (rm i : ℝ) ≤ t ∧
        (s : ℝ) / (rT i : ℝ) ≤ t ∧ (s : ℝ) / (ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ),
      IsOpen O → S ⊆ O →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      (∀ i ∈ I, JetBudget (J+1) (rm i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (m i) (M i)) →
      (∀ i ∈ I, JetBudget (J+1) (rT i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (T i) (P i)) →
      (∀ i ∈ I, JetBudget (J+1) (ru i) Ω ((fun y : D => c + (s : ℝ) • y) '' S) (u i) (R i)) →
      let k := fun a : Fin 2 => (a.val : ℤ) + 1
      let L : Finset (Fin 2) := Finset.univ
      let point := fun y : D => c + (s : ℝ) • y
      let θ := fun (i : ι) (y : D) => angle i + nativePhase (φ i) c s y
      let pos := fun (y : D) => ∑ i ∈ I, m i (point y) • T i (point y)
        (harmonicPrimitive L k (u i (point y)).1 (u i (point y)).2 (θ i y))
      let fast := fun (y : D) => ∑ i ∈ I, (fderiv ℝ (φ i) (point y)).smulRight
        (m i (point y) • T i (point y)
          (harmonicPrimitiveVelocity L k (u i (point y)).1 (u i (point y)).2 (θ i y)))
      JetBudget J nativeScale O S
        (fun y => nativeChartGramForm (fderiv ℝ pos y) - nativeChartGramForm (fast y))
        (H * t * (∑ i ∈ I, M i * P i * R i)^2) := by
  classical
  have slow (i : {i // i ∈ I}) := MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget
    (d := d) (N := N) J (φ i) K Ω hK hΩ hKΩ (hφ i i.property)
  have rapid (i : {i // i ∈ I}) := MaskedFourModeFastVelocity.exists_masked_fourModePrimitive_fast_velocity_budget
    (d := d) (N := N) J (φ i) K Ω hK hΩ hKΩ (hφ i i.property)
  choose a ha aRows using slow
  choose b hb bRows using rapid
  let A := 1 + ∑ i ∈ I.attach, a i
  let B := 1 + ∑ i ∈ I.attach, b i
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (ha i).le)
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hb i).le)
  have smallA (i : {i // i ∈ I}) : a i ≤ A :=
    (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_attach I i)).trans (le_add_of_nonneg_left zero_le_one)
  have smallB (i : {i // i ∈ I}) : b i ≤ B :=
    (Finset.single_le_sum (fun j _ => (hb j).le) (Finset.mem_attach I i)).trans (le_add_of_nonneg_left zero_le_one)
  let Z := (2:ℝ)^J
  have hZ : 0 < Z := pow_pos (by norm_num) _
  refine ⟨Z*(6*A*B+9*A^2), by positivity, ?_⟩
  intro M P R c s rm rT ru t hs ht ht₁ hratio O S m T u angle hO hSO hmaps hobs hm hT hu
  intro k L point θ pos fast
  let p (i : ι) := M i * P i * R i
  let W := ∑ i ∈ I, p i
  have hp (i : ι) (hi : i ∈ I) : 0 ≤ p i :=
    mul_nonneg (mul_nonneg (hm i hi).2.1 (hT i hi).2.1) (hu i hi).2.1
  have hW : 0 ≤ W := Finset.sum_nonneg hp
  let wave (i : ι) (y : D) := harmonicPrimitive L k (u i (point y)).1 (u i (point y)).2 (θ i y)
  let velocity (i : ι) (y : D) := harmonicPrimitiveVelocity L k (u i (point y)).1 (u i (point y)).2 (θ i y)
  let Y (i : ι) (y : D) := m i (point y) • T i (point y) (wave i y)
  let op (i : ι) (y : D) := (fderiv ℝ (φ i) (point y)).smulRight (m i (point y) • T i (point y) (velocity i y))
  let e (i : ι) (v y : D) := fderiv ℝ (Y i) y v - op i y v
  let Fv (v y : D) := ∑ i ∈ I, op i y v
  let Ev (v y : D) := ∑ i ∈ I, e i v y
  have pointSmooth : ContDiff ℝ ∞ point := contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have affine (j : ℕ) : ContDiffOn ℝ j point O := (pointSmooth.of_le (by simp)).contDiffOn
  have hrows (i : ι) (hi : i ∈ I) :
      ContDiffOn ℝ (J+1 : ℕ) (Y i) O ∧ ContDiffOn ℝ J (op i) O := by
    have φhigh : ContDiffOn ℝ (J+1 : ℕ) (φ i) Ω := (hφ i hi).of_le (by simp)
    have hθ : ContDiffOn ℝ (J+1 : ℕ) (θ i) O :=
      contDiffOn_const.add ((φhigh.comp (affine _) hmaps).const_smul (s : ℝ)⁻¹)
    have hpair := ((hu i hi).1.comp (affine _) hmaps).prodMk hθ
    have hw := ((wave_smooth (d := d) (J+1) L k).1.comp_contDiffOn hpair)
    have hv := ((wave_smooth (d := d) (J+1) L k).2.comp_contDiffOn hpair)
    have mask := (hm i hi).1.comp (affine _) hmaps
    have trans := (hT i hi).1.comp (affine _) hmaps
    have dφ : ContDiffOn ℝ J (fderiv ℝ (φ i)) Ω := φhigh.fderiv_of_isOpen hΩ (by simp)
    exact ⟨mask.smul (trans.clm_apply hw),
      (dφ.comp (affine J) hmaps).smulRight
        ((mask.smul (trans.clm_apply hv)).of_le (by simp))⟩
  have hpos : ContDiffOn ℝ (J+1 : ℕ) pos O := ContDiffOn.sum fun i hi => (hrows i hi).1
  have hfast : ContDiffOn ℝ J fast O := ContDiffOn.sum fun i hi => (hrows i hi).2
  have dpos : ContDiffOn ℝ J (fderiv ℝ pos) O := hpos.fderiv_of_isOpen hO (by simp)
  have hform := (form_smooth dpos).sub (form_smooth hfast)
  have pair (i : ι) (hi : i ∈ I) (v : D) (hv : ‖v‖ ≤ 1) :
      JetBudget J nativeScale O S (e i v) (3*A*t*p i) ∧
      JetBudget J nativeScale O S (fun y => op i y v) (B*p i) := by
    obtain ⟨rmLe, rTLe, ruLe⟩ := hratio i hi
    have widths (r : {w : ℝ // 0 < w}) (hr : (s : ℝ)/(r : ℝ) ≤ t) : (s : ℝ) ≤ (r : ℝ) := by
      simpa using (div_le_iff₀ r.property).mp (hr.trans ht₁)
    have slowRow := (aRows ⟨i, hi⟩ (M i) (P i) (R i) c s (rm i) (rT i) (ru i)
      hs (widths _ rmLe) (widths _ rTLe) (widths _ ruLe) O S (m i) (T i) (u i)
      hO hSO hmaps hobs (hm i hi) (hT i hi) (hu i hi) (angle i) v hv).2
    have fastRow := bRows ⟨i, hi⟩ (M i) (P i) (R i) c s (rm i) (rT i) (ru i)
      hs (widths _ rmLe) (widths _ rTLe) (widths _ ruLe) O S (m i) (T i) (u i)
      hO hSO hmaps hobs (lower_grade (hm i hi)) (lower_grade (hT i hi)) (lower_grade (hu i hi)) (angle i) v hv
    have eq (y : D) :
        m i (point y) • T i (point y) (fderiv ℝ (φ i) (point y) v • velocity i y) = op i y v := by
      simp only [op, ContinuousLinearMap.smulRight_apply, map_smul, smul_comm (m i (point y))]
    change JetBudget J nativeScale O S (fun y => fderiv ℝ (Y i) y v -
      m i (point y) • T i (point y) (fderiv ℝ (φ i) (point y) v • velocity i y)) _ at slowRow
    simp_rw [eq] at slowRow
    constructor
    · apply JetBudget.le slowRow
      have ratio : (s : ℝ)/(rm i : ℝ) + (s : ℝ)/(rT i : ℝ) + (s : ℝ)/(ru i : ℝ) ≤ 3*t := by linarith
      calc
        _ = (a ⟨i, hi⟩ * p i) *
            ((s : ℝ)/(rm i : ℝ) + (s : ℝ)/(rT i : ℝ) + (s : ℝ)/(ru i : ℝ)) := by dsimp [p]; ring
        _ ≤ (A * p i) * (3*t) := mul_le_mul
          (mul_le_mul_of_nonneg_right (smallA _) (hp i hi)) ratio
          (add_nonneg (add_nonneg (div_nonneg s.property.le (rm i).property.le)
            (div_nonneg s.property.le (rT i).property.le)) (div_nonneg s.property.le (ru i).property.le))
          (mul_nonneg hA.le (hp i hi))
        _ = _ := by ring
    · apply JetBudget.le fastRow
      calc
        _ = b ⟨i, hi⟩ * p i := by dsimp only [p]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (smallB _) (hp i hi)
  have bE (v : D) (hv : ‖v‖ ≤ 1) : JetBudget J nativeScale O S (Ev v) (3*A*t*W) := by
    simpa only [W, Finset.mul_sum] using
      (sum_budget hO hSO I (fun i => e i v) (fun i => 3*A*t*p i) (fun i hi => (pair i hi v hv).1))
  have bF (v : D) (hv : ‖v‖ ≤ 1) : JetBudget J nativeScale O S (Fv v) (B*W) := by
    simpa only [W, Finset.mul_sum] using
      (sum_budget hO hSO I (fun i y => op i y v) (fun i => B*p i) (fun i hi => (pair i hi v hv).2))
  have fastEq (v x : D) : fast x v = Fv v x := by
    change (∑ i ∈ I, op i x) v = ∑ i ∈ I, op i x v
    simp only [sum_apply]
  have velocityEq (v x : D) (hx : x ∈ O) : fderiv ℝ pos x v = Fv v x + Ev v x := by
    change fderiv ℝ (fun y => ∑ i ∈ I, Y i y) x v = _
    rw [fderiv_fun_sum (fun i hi => ((hrows i hi).1.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))]
    simp only [sum_apply, Fv, Ev, e, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    abel
  let discrepancy (y : D) : Form := nativeChartGramForm (fderiv ℝ pos y) - nativeChartGramForm (fast y)
  change JetBudget J nativeScale O S discrepancy (Z*(6*A*B+9*A^2)*t*W^2)
  refine ⟨hform, NativeCircleTensor.norm_jet_of_unit_slots discrepancy J O S hO hSO hform _ (by positivity) ?_⟩
  intro v w hv hw
  have fe := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) (bF v hv) (bE w hw)
  have ef := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) (bE v hv) (bF w hw)
  have ee := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ) (bE v hv) (bE w hw)
  have all := JetBudget.add hO hSO (JetBudget.add hO hSO fe ef) ee
  have price : Z*(B*W)*(3*A*t*W) + Z*(3*A*t*W)*(B*W) + Z*(3*A*t*W)*(3*A*t*W) ≤
      Z*(6*A*B+9*A^2)*t*W^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 9*Z*A^2*W^2 by positivity) (mul_nonneg ht (sub_nonneg.mpr ht₁))]
  refine (budget_on hO hSO (JetBudget.le all price) (f := fun y => discrepancy y v w) ?_).2
  intro x hx
  change inner ℝ (fderiv ℝ pos x v) (fderiv ℝ pos x w) - inner ℝ (fast x v) (fast x w) =
    inner ℝ (Fv v x) (Ev w x) + inner ℝ (Ev v x) (Fv w x) + inner ℝ (Ev v x) (Ev w x)
  rw [velocityEq v x hx, velocityEq w x hx, fastEq, fastEq]
  simp only [inner_add_left, inner_add_right]
  ring

end CriticalEmbedding.ThirdBatch07.FourModeResidualPacketGram
