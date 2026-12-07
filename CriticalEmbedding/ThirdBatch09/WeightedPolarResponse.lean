import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.NormalResponse
import Initialization.Geometry.CenteredRescaling

noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch09
open Installation Installation.NativeAccelerationJets

variable {n N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => X →L[ℝ] Y

theorem exists_weighted_frameResponse_jets (J : ℕ) (a M : ℝ) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (σ : {r : ℝ // 0 < r}) (μ : ℝ), 0 < μ → μ ≤ 1 →
      ∀ (O : Set X), IsOpen O → ∀ (A H : X → Frame),
        ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ H O →
        (∀ x ∈ O, ∀ v : X, a * ‖v‖ ≤ ‖A x v‖) →
        (∀ x ∈ O, ‖H x‖ ≤ a / 12) →
        WeightedJetBound (J + 1) σ O A M → WeightedJetBound (J + 1) σ O H M →
        JetBudget J σ O O (NormalResponse.frameResponse A H μ) K := by
  classical
  obtain ⟨C, hC, hmatrix⟩ := UniformPolar.exists_uniform_transport_jet_bounds (E := X) (F := Y) M a ha
  let T := (Finset.range (J + 2)).sum C
  have hT (i : ℕ) (hi : i ≤ J + 1) : C i ≤ T :=
    Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_range.mpr (by omega))
  have hT₀ : 0 < T := (hC 0).trans_le (hT 0 (Nat.zero_le _))
  let B := 2 * M
  let D₀ := 1 + B + 2 ^ (J + 1) * B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 1 ≤ D₀ := by
    dsimp only [D₀]
    linarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(J+1)) hB]
  let K := ((J + 1).factorial : ℝ) * T * D₀ ^ (J + 1)
  have hK : 0 < K := by
    dsimp only [K]
    have : 0 < D₀ := zero_lt_one.trans_le hD
    positivity
  refine ⟨K, hK, ?_⟩
  intro σ μ hμ hμ₁ O hO A H hA hH hlower hsmall bA bH
  let L : X → X := fun y => (σ : ℝ) • y
  let O' := L ⁻¹' O
  have hL : ContDiff ℝ ∞ L := contDiff_id.const_smul _
  have hO' : IsOpen O' := hO.preimage hL.continuous
  have hinv (x : X) : L ((σ : ℝ)⁻¹ • x) = x := by
    simp only [L, smul_smul, mul_inv_cancel₀ σ.property.ne', one_smul]
  have dilation {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      (g : X → Z) (j : ℕ) (y : X) :
      ‖iteratedFDeriv ℝ j (g ∘ L) y‖ = (σ : ℝ)^j * ‖iteratedFDeriv ℝ j g (L y)‖ := by
    have hd := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      g (0 : X) (T := (σ : ℝ)⁻¹) (inv_ne_zero σ.property.ne') j y
    simp only [inv_inv, zero_add] at hd
    change ‖iteratedFDeriv ℝ j (fun z => g ((σ : ℝ) • z)) y‖ = _
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg σ.property.le j)]
  have unitJets (g : X → Frame) (hg : ContDiffOn ℝ ∞ g O)
      (bg : WeightedJetBound (J + 1) σ O g M) :
      JetBudget (J + 1) DonorGramJets.nativeScale O' O' (g ∘ L) M := by
    refine ⟨(hg.comp hL.contDiffOn (fun _ hy => hy)).of_le (by simp), hM, ?_⟩
    intro j hj y hy
    change (1 : ℝ)^j * ‖iteratedFDeriv ℝ j (g ∘ L) y‖ ≤ M
    rw [one_pow, one_mul, dilation]
    exact bg.2 j hj (L y) hy
  let A' := A ∘ L
  let W := (2 : ℝ) • (H ∘ L)
  have hA' : ContDiffOn ℝ ∞ A' O' := hA.comp hL.contDiffOn (fun _ hy => hy)
  have hW : ContDiffOn ℝ ∞ W O' := (hH.comp hL.contDiffOn (fun _ hy => hy)).const_smul (2 : ℝ)
  have bA' : JetBudget (J + 1) DonorGramJets.nativeScale O' O' A' B :=
    (unitJets A hA bA).le (by dsimp only [B]; linarith)
  have bW : JetBudget (J + 1) DonorGramJets.nativeScale O' O' W B := by
    simpa only [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using
      JetBudget.const_smul hO' Subset.rfl (2 : ℝ) (unitJets H hH bH)
  let I := Ioo (-1 : ℝ) 1
  let U := I ×ˢ O'
  let data := fun q : ℝ × X => (A' q.2, q.1 • W q.2)
  let G := UniformPolar.transportRemainder ∘ data
  have hI : IsOpen I := isOpen_Ioo
  have hU : IsOpen U := hI.prod hO'
  have ht (t : ℝ) (ht : t ∈ I) : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hclass (q : ℝ × X) (hq : q ∈ U) : data q ∈ UniformPolar.transportClass M a := by
    refine ⟨⟨?_, hlower (L q.2) hq.2⟩, ?_⟩
    · simpa only [data, A', Function.comp_apply, pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        bA.2 0 (Nat.zero_le _) (L q.2) hq.2
    · have hw : ‖W q.2‖ ≤ a / 6 := by
        change ‖(2 : ℝ) • H (L q.2)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        linarith only [hsmall (L q.2) hq.2]
      change q.1 • W q.2 ∈ Metric.closedBall 0 (a / 6)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ht q.1 hq.1)).trans hw
  have hdata : ContDiffOn ℝ ∞ data U :=
    (hA'.comp contDiffOn_snd (fun _ h => h.2)).prodMk
      (contDiffOn_fst.smul (hW.comp contDiffOn_snd (fun _ h => h.2)))
  have houter (q : ℝ × X) (hq : q ∈ U) :
      ContDiffAt ℝ ∞ UniformPolar.transportRemainder (data q) :=
    UniformPolar.contDiffAt_transportRemainder _ _ a ha (hclass q hq).1.2
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hclass q hq).2)
  have hG : ContDiffOn ℝ ∞ G U := fun q hq =>
    (houter q hq).comp_contDiffWithinAt q (hdata q hq)
  have bdata := NativeJointFrameJets.joint_frame_jets
    (J + 1) O' hO' I hI ht A' W hA' hW B bA'.2 bW.2
  have joint (j : ℕ) (hj : j ≤ J + 1) (q : ℝ × X) (hq : q ∈ U) :
      ‖iteratedFDeriv ℝ j G q‖ ≤ K := by
    have hc := NativeJointFrameJets.local_comp_bound j UniformPolar.transportRemainder data q T D₀
      ((houter q hq).of_le (by simp)) ((hdata.contDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (fun i hi => (hmatrix i (data q) (hclass q hq)).trans (hT i (hi.trans hj)))
      (fun i hi hij => by
        have bh : ‖iteratedFDeriv ℝ i data q‖ ≤ B + 2^(J+1)*B := by
          simpa only [one_pow, one_mul] using bdata.2.2 i (hij.trans hj) q hq
        apply bh.trans ((show B + 2^(J+1)*B ≤ D₀ by dsimp only [D₀]; linarith).trans ?_)
        simpa only [pow_one] using pow_le_pow_right₀ hD hi)
    have hfac : (j.factorial : ℝ) ≤ (J+1).factorial := by exact_mod_cast Nat.factorial_le hj
    exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hT₀.le)
      (pow_le_pow_right₀ hD hj) (pow_nonneg (zero_le_one.trans hD) _) (by positivity))
  let raw := fun x => UniformPolar.transportRemainder (A x, μ • H x)
  have hraw : ContDiffOn ℝ ∞ raw O := by
    intro x hx
    have hh : ‖μ • H x‖ ≤ a/6 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
      exact (mul_le_of_le_one_left (norm_nonneg _) hμ₁).trans ((hsmall x hx).trans (by linarith))
    exact (UniformPolar.contDiffAt_transportRemainder _ _ a ha (hlower x hx) hh).comp_contDiffWithinAt
      x ((hA.prodMk (hH.const_smul μ)) x hx)
  have hseg (t : ℝ) (ht' : t ∈ Icc 0 (μ/2)) : t ∈ I := by
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hzero : (fun y : X => G (0, y)) = 0 := by
    funext y
    change UniformPolar.transportRemainder (A' y, (0 : ℝ) • W y) = 0
    exact (congrArg (fun D : Frame => UniformPolar.transportRemainder (A' y, D))
      (zero_smul ℝ (W y))).trans (UniformPolar.transportRemainder_zero (A' y))
  have hend : (fun y : X => G (μ/2, y)) = raw ∘ L := by
    funext y
    change UniformPolar.transportRemainder (A (L y), (μ/2) • ((2 : ℝ) • H (L y))) =
      UniformPolar.transportRemainder (A (L y), μ • H (L y))
    rw [smul_smul, show μ/2*2 = μ by ring]
  refine ⟨(hraw.const_smul μ⁻¹).of_le (by simp), hK.le, ?_⟩
  intro j hj z hz
  let y := (σ : ℝ)⁻¹ • z
  have hy : y ∈ O' := by
    change L ((σ : ℝ)⁻¹ • z) ∈ O
    rwa [hinv]
  have hslice := NativeSlopeJetDifference.norm_spatial_slice_sub j G U hU
    (hG.of_le (by simp)) (μ/2) K (by positivity) y
    (fun t ht' => ⟨hseg t ht', hy⟩)
    (fun t ht' => joint (j+1) (by omega) (t,y) ⟨hseg t ht', hy⟩)
  rw [hzero, hend] at hslice
  have bound : (σ : ℝ)^j * ‖iteratedFDeriv ℝ j raw z‖ ≤ K*(μ/2) := by
    simpa only [iteratedFDeriv_zero, Pi.zero_apply, sub_zero, dilation, y, hinv] using hslice
  change (σ : ℝ)^j * ‖iteratedFDeriv ℝ j (μ⁻¹ • raw) z‖ ≤ K
  rw [iteratedFDeriv_const_smul_apply ((hraw.contDiffAt (hO.mem_nhds hz)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
  calc
    _ = μ⁻¹ * ((σ : ℝ)^j * ‖iteratedFDeriv ℝ j raw z‖) := by ring
    _ ≤ μ⁻¹ * (K * (μ/2)) := mul_le_mul_of_nonneg_left bound (inv_pos.mpr hμ).le
    _ = K/2 := by field_simp [hμ.ne'] <;> ring
    _ ≤ K := by linarith

end CriticalEmbedding.ThirdBatch09
end
