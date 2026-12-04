import CriticalEmbedding.Installation.NativeJointFrameJets
import CriticalEmbedding.Installation.UniformPolar
import CriticalEmbedding.Installation.NativeTangentialFactor

/-! The actual normal polar operator has a first-order slope factor in
every fixed spatial derivative. Only old and unit-increment frame jets
and the old singular-value reserve are measured. -/
noncomputable section
open Set Filter Metric GlobalEmbedding.NormalPolar
open scoped Topology ContDiff
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.FirstJetClass CriticalEmbedding.Installation.UniformPolar
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeSlopeJetDifference CriticalEmbedding.Installation.NativeJointFrameJets

namespace CriticalEmbedding.Installation.NativePolarDifferenceJets
variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Frame" => D →L[ℝ] V

/-- The price and slope threshold precede the actual domain, immersion
and increment. The smooth ambient extension acts as the true normal
isometry on the old normal range. -/
private theorem exists_response_jets (J : ℕ) (b M : ℝ) (hb : 0<b) (hM : 0≤M)
    (resp : Frame × Frame → V →L[ℝ] V) (hdiag : ∀ A, resp (A,0) = 0)
    (hresp : ∀ q ∈ transportClass M b, ContDiffAt ℝ ∞ resp q) :
    ∃ K > 0, ∃ δ > 0, ∀ (μ : ℝ), 0≤μ → μ≤δ → ∀ (O : Set D), IsOpen O →
    ∀ (A W : D → Frame), ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ W O →
    (∀ x ∈ O, ∀ v, b*‖v‖ ≤ ‖A x v‖) →
    WeightedJetBound (J+1) nativeScale O A M → WeightedJetBound (J+1) nativeScale O W M →
    JetBudget J nativeScale O O (fun x => resp (A x,μ • W x)) (K*μ) := by
  have bounds (j : ℕ) : ∃ C > 0, ∀ q ∈ transportClass M b, ‖iteratedFDeriv ℝ j resp q‖ ≤ C := by
    have hs : ContinuousOn (iteratedFDeriv ℝ j resp) (transportClass M b) :=
      fun q hq => ((hresp q hq).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,hC⟩ := (isCompact_transportClass (E:=D) (F:=V) M b).exists_bound_of_continuousOn (f:=iteratedFDeriv ℝ j resp) hs
    exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun q hq => (hC q hq).trans (le_max_left _ _)⟩
  choose C hC core using bounds
  let T := ∑ i ∈ Finset.range (J+2), C i
  have htC (i : ℕ) (hi : i ≤ J+1) : C i ≤ T := by
    apply Finset.single_le_sum (fun i _ => (hC i).le)
    exact Finset.mem_range.mpr (by omega)
  have hT : 0<T := (hC 0).trans_le (htC 0 (Nat.zero_le _))
  let D0 := M+2^(J+1)*M+1
  have hD : 1≤D0 := by
    dsimp only [D0]
    have h : 0≤(2:ℝ)^(J+1)*M := by positivity
    linarith
  let K := ((J+1).factorial:ℝ)*T*D0^(J+1)
  have hK : 0<K := by dsimp only [K]; positivity
  let δ := min (1/2:ℝ) ((b/12)/(M+1))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  refine ⟨K,hK,δ,hδ,?_⟩
  intro μ hμ hμδ O hO A W hA hW hl ba bw
  let I := Ioo (-2*δ) (2*δ)
  let U := I ×ˢ O
  let data := fun q : ℝ × D => (A q.2,q.1 • W q.2)
  let G := resp ∘ data
  have hI : IsOpen I := isOpen_Ioo
  have hU : IsOpen U := hI.prod hO
  have hδ1 : δ≤1/2 := min_le_left _ _
  have ht (t : ℝ) (h : t ∈ I) : |t| ≤ 2*δ := abs_le.mpr ⟨by linarith [h.1],h.2.le⟩
  have h1 t (h : t∈I) : |t|≤1 := (ht t h).trans (by linarith)
  have hseg t (h : t∈Icc 0 μ) : t∈I := ⟨by linarith [h.1],by linarith [h.2]⟩
  have hm : 2*δ*M ≤ b/6 := by
    have h := (le_div_iff₀ (show 0<M+1 by linarith)).mp (min_le_right (1/2:ℝ) ((b/12)/(M+1)))
    change δ*(M+1) ≤ b/12 at h
    nlinarith
  have bnorm (f : D → Frame) (h : WeightedJetBound (J+1) nativeScale O f M) (x : D) (hx : x∈O) : ‖f x‖≤M := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_zero] using h.2 0 (Nat.zero_le _) x hx
  have classBound (q : ℝ × D) (hq : q∈U) : data q ∈ transportClass M b := by
    refine ⟨⟨bnorm A ba _ hq.2,hl _ hq.2⟩,?_⟩
    change q.1 • W q.2 ∈ closedBall 0 (b/6)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul (ht _ hq.1) (bnorm W bw _ hq.2) (norm_nonneg _) (by positivity)).trans hm
  have hs : ContDiffOn ℝ ∞ data U := (hA.comp contDiffOn_snd (fun _ hy => hy.2)).prodMk
    (contDiffOn_fst.smul (hW.comp contDiffOn_snd (fun _ hy => hy.2)))
  have houter (q : ℝ × D) (hq : q ∈ U) : ContDiffAt ℝ ∞ resp (data q) := hresp _ (classBound q hq)
  have hG : ContDiffOn ℝ ∞ G U := fun q hq =>
    (houter q hq).comp_contDiffWithinAt q (hs q hq)
  obtain ⟨_,_,bound⟩ := joint_frame_jets (J+1) O hO I hI h1 A W hA hW M ba bw
  have joint (j : ℕ) (hj : j≤J+1) (q : ℝ × D) (hq : q ∈ U) : ‖iteratedFDeriv ℝ j G q‖ ≤ K := by
    have hg := (houter q hq).of_le (m:=(j:ℕ∞ω)) (by simp)
    have hf := (hs.contDiffAt (hU.mem_nhds hq)).of_le (m:=(j:ℕ∞ω)) (by simp)
    have hh := local_comp_bound j resp data q T D0 hg hf
      (fun i hi => (core i _ (classBound q hq)).trans (htC _ (hi.trans hj))) (fun i hi hij => by
        have bh : ‖iteratedFDeriv ℝ i data q‖ ≤ M+2^(J+1)*M := by
          simpa only [one_pow,one_mul] using bound i (hij.trans hj) q hq
        apply bh.trans
        apply (show M+2^(J+1)*M ≤ D0 by dsimp only [D0]; linarith).trans
        simpa only [pow_one] using pow_le_pow_right₀ hD hi)
    have hfac : (j.factorial:ℝ) ≤ (J+1).factorial := by exact_mod_cast Nat.factorial_le hj
    exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hT.le) (pow_le_pow_right₀ hD hj)
      (pow_nonneg (zero_le_one.trans hD) _) (by positivity))
  have hslice : ContDiffOn ℝ ∞ (fun x => G (μ,x)) O :=
    hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hseg _ ⟨hμ,le_rfl⟩,hx⟩)
  refine ⟨hslice.of_le (by simp),mul_nonneg hK.le hμ,?_⟩
  intro j hj x hx
  have ff : (fun y => G (0,y)) = 0 := by
    funext x
    change resp (A x,(0:ℝ) • W x) = 0
    exact (congrArg (fun v : Frame => resp (A x,v)) (zero_smul ℝ (W x))).trans (hdiag (A x))
  have h := norm_spatial_slice_sub j G U hU (hG.of_le (by simp)) μ K hμ x
    (fun t ht => ⟨hseg t ht,hx⟩) (fun t ht => joint (j+1) (by omega) _ ⟨hseg t ht,hx⟩)
  rw [ff] at h
  simpa only [iteratedFDeriv_zero,Pi.zero_apply,sub_zero,one_pow,one_mul,G,data,Function.comp_apply] using h

theorem exists_spatial_polar_difference_jets (J : ℕ) (b M : ℝ) (hb : 0<b) (hM : 0≤M) :
    ∃ K > 0, ∃ δ > 0, ∀ (μ : ℝ), 0≤μ → μ≤δ → ∀ (O : Set D), IsOpen O →
    ∀ (A W : D → Frame), ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ W O →
    (∀ x ∈ O, ∀ v, b*‖v‖ ≤ ‖A x v‖) →
    WeightedJetBound (J+1) nativeScale O A M → WeightedJetBound (J+1) nativeScale O W M →
    JetBudget J nativeScale O O (fun x => transportRemainder (A x,μ • W x)) (K*μ) := by
  exact exists_response_jets J b M hb hM transportRemainder transportRemainder_zero (fun q hq =>
    contDiffAt_transportRemainder _ _ b hb hq.1.2 (by simpa only [mem_closedBall,dist_zero_right] using hq.2))

/-- The discrepancy compares the new normal projection with the full
ambient extension of the actual old-to-new normal isometry. -/
def projectionPolarDifference (q : Frame × Frame) : V →L[ℝ] V :=
  (firstJetNormal (q.1+q.2)).starProjection - (firstJetNormal q.1).starProjection - transportRemainder q

theorem projectionPolarDifference_eq (A W : Frame) :
    projectionPolarDifference (A,W) = (firstJetNormal (A+W)).starProjection -
      actualPolarOperator (firstJetNormal (A+W)).starProjection (firstJetNormal A).starProjection := by
  unfold projectionPolarDifference transportRemainder
  abel

theorem exists_projection_polar_difference_jets (J : ℕ) (b M : ℝ) (hb : 0<b) (hM : 0≤M) :
    ∃ K > 0, ∃ δ > 0, ∀ (μ : ℝ), 0≤μ → μ≤δ → ∀ (O : Set D), IsOpen O →
    ∀ (A W : D → Frame), ContDiffOn ℝ ∞ A O → ContDiffOn ℝ ∞ W O →
    (∀ x ∈ O, ∀ v, b*‖v‖ ≤ ‖A x v‖) →
    WeightedJetBound (J+1) nativeScale O A M → WeightedJetBound (J+1) nativeScale O W M →
    JetBudget J nativeScale O O (fun x => projectionPolarDifference (A x,μ • W x)) (K*μ) := by
  apply exists_response_jets J b M hb hM projectionPolarDifference
  · intro A
    simp [projectionPolarDifference]
  · intro q hq
    have hD : ‖q.2‖ ≤ b/6 := by simpa only [mem_closedBall,dist_zero_right] using hq.2
    have hsmall : (1:ℝ)*‖q.2‖ ≤ b/2 := by linarith
    have hl (v : D) : (b/2)*‖v‖ ≤ ‖(q.1+q.2) v‖ := by
      simpa only [one_smul] using perturbed_frame_lower q.1 q.2 b 1 zero_le_one hq.1.2 hsmall v
    have hn := (contDiffAt_normalProjection (q.1+q.2) (b/2) (half_pos hb) hl).comp q (contDiffAt_fst.add contDiffAt_snd)
    have ho := (contDiffAt_normalProjection q.1 b hb hq.1.2).comp q contDiffAt_fst
    exact (hn.sub ho).sub (contDiffAt_transportRemainder _ _ b hb hq.1.2 hD)

end CriticalEmbedding.Installation.NativePolarDifferenceJets
