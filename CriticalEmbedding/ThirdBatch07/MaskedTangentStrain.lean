import CriticalEmbedding.ThirdBatch07.MaskedFourModeSlowVelocity
import CriticalEmbedding.Installation.NativeCircleTensor
import CriticalEmbedding.NewBatch09.GramOperators

noncomputable section
open Filter
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets
namespace CriticalEmbedding.ThirdBatch07
variable {n d N : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
private local instance diffNorm : NormedAddCommGroup (D →L[ℝ] V) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance diffSpace : NormedSpace ℝ (D →L[ℝ] V) := inferInstance
private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm : NormedAddCommGroup ((D →L[ℝ] V) →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace : NormedSpace ℝ ((D →L[ℝ] V) →L[ℝ] Form) := inferInstance
private local instance doubleNorm : NormedAddCommGroup
    ((D →L[ℝ] V) →L[ℝ] (D →L[ℝ] V) →L[ℝ] Form) :=
  ContinuousLinearMap.toNormedAddCommGroup

set_option synthInstance.maxHeartbeats 100000
local notation "Coeff" => (Fin 2 → F) × (Fin 2 → F)

private theorem strain_sum_budget {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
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

private theorem strain_budget_on {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {f g : D → G} {K : ℝ} (hg : JetBudget J nativeScale O S g K)
    (he : ∀ x ∈ O, f x = g x) : JetBudget J nativeScale O S f K := by
  refine ⟨hg.1.congr he, hg.2.1, ?_⟩
  intro j hj x hx
  have near : f =ᶠ[𝓝 x] g := by
    filter_upwards [hO.mem_nhds (hSO hx)] with y hy using he y hy
  rw [(near.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hg.2.2 j hj x hx

private theorem strain_wave_smooth (j : ℕ) (L : Finset (Fin 2)) (k : Fin 2 → ℤ) :
    ContDiff ℝ j (fun q : Coeff × ℝ => harmonicPrimitive L k q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ j (fun q : Coeff × ℝ => harmonicPrimitiveVelocity L k q.1.1 q.1.2 q.2) := by
  constructor <;> dsimp only [harmonicPrimitive, harmonicPrimitiveVelocity, trigWave]
  all_goals
    apply ContDiff.sum
    intro i _
    fun_prop


private theorem strain_old_slot {J : ℕ} {O S : Set D} (hO : IsOpen O) (hSO : S ⊆ O)
    {L : D → D →L[ℝ] V} {A : ℝ} (hL : JetBudget J nativeScale O S L A)
    (v : D) (hv : ‖v‖ ≤ 1) : JetBudget J nativeScale O S (fun y => L y v) A := by
  refine ⟨hL.1.clm_apply (g := fun _ => v) contDiffOn_const, hL.2.1, ?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have eval := norm_iteratedFDeriv_clm_apply_const (c := v)
    (hL.1.contDiffAt (hO.mem_nhds (hSO hx))) hj'
  have small : ‖iteratedFDeriv ℝ j (fun y => L y v) x‖ ≤ ‖iteratedFDeriv ℝ j L x‖ :=
    eval.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hv
      (norm_nonneg (iteratedFDeriv ℝ j L x))))
  exact (mul_le_mul_of_nonneg_left small (pow_nonneg nativeScale.property.le _)).trans
    (hL.2.2 j hj x hx)

theorem masked_tangent_strain_consumer
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω) :
    ∃ H > (0 : ℝ), ∀ (A μ : ℝ) (M P R : ι → ℝ) (c : D) (s : {w : ℝ // 0 < w})
      (rm rT ru : ι → {w : ℝ // 0 < w}) (t : ℝ), 0 < μ → (s : ℝ) ≤ 1 →
      0 ≤ t → t ≤ 1 →
      (∀ i ∈ I, (s : ℝ) / (rm i : ℝ) ≤ t ∧
        (s : ℝ) / (rT i : ℝ) ≤ t ∧ (s : ℝ) / (ru i : ℝ) ≤ t) →
      ∀ (O S : Set D) (m : ι → D → ℝ) (T : ι → D → F →L[ℝ] V)
        (u : ι → D → (Fin 2 → F) × (Fin 2 → F)) (angle : ι → ℝ) (old : D → V),
      IsOpen O → S ⊆ O → DifferentiableOn ℝ old O →
      JetBudget J nativeScale O S (fderiv ℝ old) A →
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
      let mixed := fun (y : D) (L : D →L[ℝ] V) =>
        NewBatch09.orderedGram (fderiv ℝ old y) L + NewBatch09.orderedGram L (fderiv ℝ old y)
      JetBudget J nativeScale O S
        (fun y => (μ^2)⁻¹ • mixed y (fderiv ℝ ((μ^2) • pos) y) - mixed y (fast y))
        (H * A * t * (∑ i ∈ I, M i * P i * R i)) := by
  classical
  have slow (i : {i // i ∈ I}) :=
    MaskedFourModeSlowVelocity.exists_masked_fourModePrimitive_slow_velocity_budget
      (d := d) (N := N) J (φ i) K Ω hK hΩ hKΩ (hφ i i.property)
  choose a ha prices using slow
  let C := 1 + ∑ i ∈ I.attach, a i
  let B := (2 : ℝ)^J
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (ha i).le)
  have hB : 0 < B := pow_pos (by norm_num) _
  have small (i : {i // i ∈ I}) : a i ≤ C :=
    (Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_attach I i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨6*B*C, by positivity, ?_⟩
  intro A μ M P R c s rm rT ru t hμ hs ht ht₁ ratios O S m T u angle old
  intro hO hSO _hold hOld hmaps hobs hm hT hu
  intro k L point θ pos fast mixed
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
    have hw := ((strain_wave_smooth (d := d) (J+1) L k).1.comp_contDiffOn hpair)
    have hv := ((strain_wave_smooth (d := d) (J+1) L k).2.comp_contDiffOn hpair)
    have mask := (hm i hi).1.comp (affine _) hmaps
    have trans := (hT i hi).1.comp (affine _) hmaps
    have dφ : ContDiffOn ℝ J (fderiv ℝ (φ i)) Ω := φhigh.fderiv_of_isOpen hΩ (by simp)
    exact ⟨mask.smul (trans.clm_apply hw),
      (dφ.comp (affine J) hmaps).smulRight
        ((mask.smul (trans.clm_apply hv)).of_le (by simp))⟩
  have hpos : ContDiffOn ℝ (J+1 : ℕ) pos O := ContDiffOn.sum fun i hi => (hrows i hi).1
  have hfast : ContDiffOn ℝ J fast O := ContDiffOn.sum fun i hi => (hrows i hi).2
  have dpos : ContDiffOn ℝ J (fderiv ℝ pos) O := hpos.fderiv_of_isOpen hO (by simp)

  have row (i : ι) (hi : i ∈ I) (v : D) (hv : ‖v‖ ≤ 1) :
      JetBudget J nativeScale O S (e i v) (3*C*t*p i) := by
    obtain ⟨rmLe, rTLe, ruLe⟩ := ratios i hi
    have width (r : {w : ℝ // 0 < w}) (hr : (s:ℝ)/(r:ℝ) ≤ t) : (s:ℝ) ≤ (r:ℝ) := by
      simpa using (div_le_iff₀ r.property).mp (hr.trans ht₁)
    have data := (prices ⟨i, hi⟩ (M i) (P i) (R i) c s (rm i) (rT i) (ru i)
      hs (width _ rmLe) (width _ rTLe) (width _ ruLe) O S (m i) (T i) (u i)
      hO hSO hmaps hobs (hm i hi) (hT i hi) (hu i hi) (angle i) v hv).2
    have value (y : D) :
        m i (point y) • T i (point y) (fderiv ℝ (φ i) (point y) v • velocity i y) = op i y v := by
      simp only [op, ContinuousLinearMap.smulRight_apply, map_smul, smul_comm (m i (point y))]
    change JetBudget J nativeScale O S (fun y => fderiv ℝ (Y i) y v -
      m i (point y) • T i (point y) (fderiv ℝ (φ i) (point y) v • velocity i y)) _ at data
    simp_rw [value] at data
    apply JetBudget.le data
    have total : (s:ℝ)/(rm i:ℝ) + (s:ℝ)/(rT i:ℝ) + (s:ℝ)/(ru i:ℝ) ≤ 3*t := by linarith
    calc
      _ = (a ⟨i, hi⟩ * p i) * ((s:ℝ)/(rm i:ℝ) + (s:ℝ)/(rT i:ℝ) + (s:ℝ)/(ru i:ℝ)) := by
        dsimp only [p]
        ring
      _ ≤ (C * p i) * (3*t) := mul_le_mul
        (mul_le_mul_of_nonneg_right (small _) (hp i hi)) total
        (add_nonneg (add_nonneg (div_nonneg s.property.le (rm i).property.le)
          (div_nonneg s.property.le (rT i).property.le))
          (div_nonneg s.property.le (ru i).property.le))
        (mul_nonneg hC.le (hp i hi))
      _ = _ := by ring
  have bE (v : D) (hv : ‖v‖ ≤ 1) : JetBudget J nativeScale O S (Ev v) (3*C*t*W) := by
    simpa only [W, Finset.mul_sum] using
      (strain_sum_budget hO hSO I (fun i => e i v) (fun i => 3*C*t*p i) (fun i hi => row i hi v hv))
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

  let discrepancy (x : D) : Form := mixed x (fderiv ℝ pos x) - mixed x (fast x)
  have smooth {op : D → D →L[ℝ] V} (hop : ContDiffOn ℝ J op O) :
      ContDiffOn ℝ J (fun x => mixed x (op x)) O := by
    let gram : (D →L[ℝ] V) →L[ℝ] (D →L[ℝ] V) →L[ℝ] Form :=
      NewBatch09.orderedGram (X := D) (H := V)
    exact ((gram.contDiff.comp_contDiffOn hOld.1).clm_apply hop).add
      ((gram.contDiff.comp_contDiffOn hop).clm_apply hOld.1)
  have hform : ContDiffOn ℝ J discrepancy O := (smooth dpos).sub (smooth hfast)
  have hA := hOld.2.1
  have budget : JetBudget J nativeScale O S discrepancy (6*B*C*A*t*W) := by
    refine ⟨hform, NativeCircleTensor.norm_jet_of_unit_slots discrepancy J O S hO hSO hform _ (by positivity) ?_⟩
    intro v w hv hw
    have left := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ)
      (strain_old_slot hO hSO hOld v hv) (bE w hw)
    have right := JetBudget.bilinear hO hSO (innerSL ℝ) (norm_innerSL_le ℝ)
      (bE v hv) (strain_old_slot hO hSO hOld w hw)
    have sum := JetBudget.add hO hSO left right
    have price : 2^J*A*(3*C*t*W) + 2^J*(3*C*t*W)*A = 6*B*C*A*t*W := by
      dsimp only [B]
      ring
    rw [price] at sum
    refine (strain_budget_on hO hSO sum (f := fun x => discrepancy x v w) ?_).2
    intro x hx
    change (inner ℝ (fderiv ℝ old x v) (fderiv ℝ pos x w) +
      inner ℝ (fderiv ℝ pos x v) (fderiv ℝ old x w)) -
      (inner ℝ (fderiv ℝ old x v) (fast x w) + inner ℝ (fast x v) (fderiv ℝ old x w)) =
      inner ℝ (fderiv ℝ old x v) (Ev w x) + inner ℝ (Ev v x) (fderiv ℝ old x w)
    rw [velocityEq v x hx, velocityEq w x hx, fastEq, fastEq]
    simp only [inner_add_right, inner_add_left]
    ring
  apply strain_budget_on hO hSO budget
  intro y hy
  change (μ^2)⁻¹ • mixed y (fderiv ℝ ((μ^2) • pos) y) - mixed y (fast y) =
    mixed y (fderiv ℝ pos y) - mixed y (fast y)
  apply congrArg (fun z : Form => z - mixed y (fast y))
  ext v w
  change (μ^2)⁻¹ * (inner ℝ (fderiv ℝ old y v) (fderiv ℝ ((μ^2) • pos) y w) +
    inner ℝ (fderiv ℝ ((μ^2) • pos) y v) (fderiv ℝ old y w)) =
    inner ℝ (fderiv ℝ old y v) (fderiv ℝ pos y w) + inner ℝ (fderiv ℝ pos y v) (fderiv ℝ old y w)
  rw [fderiv_const_smul ((hpos.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))]
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  exact (congrArg (fun z : ℝ => (μ^2)⁻¹ * z) (mul_add (μ^2) _ _).symm).trans
    (inv_mul_cancel_left₀ (pow_ne_zero 2 hμ.ne') _)

end CriticalEmbedding.ThirdBatch07
