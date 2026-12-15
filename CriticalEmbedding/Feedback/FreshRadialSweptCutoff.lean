import CriticalEmbedding.Endpoint.NativePrimaryMaterialFamily

noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Convergence Convergence.Smoothing
open Endpoint.PrimaryGaussianTransport
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

private theorem freshRadial_plateau (K O : Set V) (ck : IsCompact K) (op : IsOpen O)
    (inside : K ⊆ O) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ O ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ J : ℕ, ∃ C ≥ (0:ℝ), ∀ i ≤ J, ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ C := by
  obtain ⟨η,A,reg,compact,supp,_,oa,mem,plateau⟩ := exists_buffer_cutoff ck op inside
  let χ := fun z => 4*η z^2/(1+η z^2)^2
  have sm : ContDiff ℝ ∞ χ :=
    (contDiff_const.mul (reg.pow 2)).div ((contDiff_const.add (reg.pow 2)).pow 2)
      (fun x => by positivity)
  have stay : tsupport χ ⊆ tsupport η := by
    apply closure_mono
    intro y hy
    change χ y ≠ 0 at hy
    intro hz
    exact hy (by simp [χ,hz])
  have cap : IsCompact (tsupport χ) := compact.of_isClosed_subset (isClosed_tsupport _) stay
  refine ⟨χ,sm,stay.trans supp,?_,?_,?_⟩
  · intro x
    change 0 ≤ 4*η x^2/(1+η x^2)^2 ∧ 4*η x^2/(1+η x^2)^2 ≤ 1
    refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (1+η x^2)^2)).mpr ?_⟩
    nlinarith only [sq_nonneg (1-η x^2)]
  · intro x hx
    filter_upwards [oa.mem_nhds (mem hx)] with y hy
    change 4*η y^2/(1+η y^2)^2 = 1
    rw [show η y=1 from plateau hy]
    norm_num
  intro J
  have atEach (i : ℕ) : ∃ c ≥ (0:ℝ), ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ c := by
    obtain ⟨c,hc⟩ := cap.exists_bound_of_continuousOn
      (sm.iteratedFDeriv_right (i:=i) (m:=∞) (by simp)).continuous.continuousOn
    refine ⟨max 0 c,le_max_left _ _,?_⟩
    intro z
    by_cases hz : z ∈ tsupport χ
    · exact (hc _ hz).trans (le_max_right _ _)
    have away : χ =ᶠ[𝓝 z] (0 : V → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hz
    rw [(away.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    exact le_max_left _ _
  choose c cp all using atEach
  refine ⟨∑ i ∈ Finset.range (J+1), c i,Finset.sum_nonneg (fun i _ => cp i),?_⟩
  intro i hi z
  exact (all i z).trans
    (Finset.single_le_sum (f:=c) (fun i _ => cp i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem freshRadial_swept_cutoff (K O : Set U) (ck : IsCompact K) (op : IsOpen O)
    (inside : K ⊆ O) :
    ∃ χ : V × U → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      ∀ J : ℕ, ∃ C ≥ (0:ℝ), ∀ (w r t : ℝ), 0 < w → w ≤ r → w ≤ t →
      ∀ o : V,
      let L := fun p : V × U => (r⁻¹ • (p.1-o),t⁻¹ • p.2)
      let fall := χ ∘ L
      ContDiff ℝ ∞ fall ∧
      (∀ z ∈ tsupport fall, z.1 ∈ ball o r ∧ t⁻¹ • z.2 ∈ O) ∧
      (∀ z : V × U, z.1 ∈ closedBall o (3*r/4) → t⁻¹ • z.2 ∈ K →
        fall =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ i ≤ J, ∀ z, w^i*‖iteratedFDeriv ℝ i fall z‖ ≤ C := by
  obtain ⟨χ,sm,supp,unit,flat,buy⟩ := freshRadial_plateau
    (closedBall (0:V) (3/4) ×ˢ K) (ball (0:V) 1 ×ˢ O)
    ((isCompact_closedBall _ _).prod ck) (isOpen_ball.prod op)
    (Set.prod_mono (closedBall_subset_ball (by norm_num)) inside)
  refine ⟨χ,sm,unit,?_⟩
  intro J
  obtain ⟨C,cn,price⟩ := buy J
  refine ⟨C,cn,?_⟩
  intro w r t wp wr wt o L fall
  have rp := wp.trans_le wr
  have tp := wp.trans_le wt
  have sl : ContDiff ℝ ∞ L :=
    ((contDiff_fst.sub contDiff_const).const_smul _).prodMk (contDiff_snd.const_smul _)
  have reg : ContDiff ℝ ∞ fall := sm.comp sl
  have scale (x : V) : ‖r⁻¹ • (x-o)‖ = dist x o / r := by
    rw [dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp),div_eq_inv_mul]
  refine ⟨reg,?_,?_,?_⟩
  · intro z hz
    have onward : tsupport fall ⊆ L ⁻¹' tsupport χ := by
      apply closure_minimal _ ((isClosed_tsupport χ).preimage sl.continuous)
      intro y hy
      change L y ∈ closure (Function.support χ)
      exact subset_closure (show L y ∈ Function.support χ from hy)
    have pair := supp (show L z ∈ tsupport χ from onward hz)
    refine ⟨?_,pair.2⟩
    have seen : ‖r⁻¹ • (z.1-o)‖ < 1 := by
      simpa only [mem_ball,dist_zero_right,L] using pair.1
    rw [scale,div_lt_iff₀ rp,one_mul] at seen
    exact mem_ball.mpr seen
  · intro z hz angle
    have core : L z ∈ closedBall (0:V) (3/4) ×ˢ K := by
      refine ⟨?_,angle⟩
      change r⁻¹ • (z.1-o) ∈ closedBall (0:V) (3/4)
      rw [mem_closedBall,dist_zero_right,scale,div_le_iff₀ rp]
      linarith only [mem_closedBall.mp hz]
    exact (flat (L z) core).comp_tendsto sl.continuous.continuousAt
  intro i hi z
  let A : V × U →L[ℝ] V × U :=
    (r⁻¹ • ContinuousLinearMap.fst ℝ V U).prod (t⁻¹ • ContinuousLinearMap.snd ℝ V U)
  let shift : V × U := (-(r⁻¹ • o),0)
  have scaled : ‖w • A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖(w • (r⁻¹ • x.1),w • (t⁻¹ • x.2))‖ ≤ ‖x‖
    rw [Prod.norm_def,smul_smul,smul_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < w*r⁻¹),abs_of_pos (by positivity : 0 < w*t⁻¹),
      ←div_eq_mul_inv,←div_eq_mul_inv]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg x.1)
      ((div_le_one rp).mpr wr)).trans (norm_fst_le x))
      ((mul_le_of_le_one_left (norm_nonneg x.2) ((div_le_one tp).mpr wt)).trans (norm_snd_le x))
  let F := fun z => χ (shift+z)
  have eq : fall = F ∘ A := by
    funext y
    change χ (r⁻¹ • (y.1-o),t⁻¹ • y.2) = χ (-(r⁻¹ • o)+r⁻¹ • y.1,0+t⁻¹ • y.2)
    rw [smul_sub,sub_eq_neg_add,zero_add]
  have sf : ContDiff ℝ ∞ F := sm.comp (contDiff_const.add contDiff_id)
  rw [eq,A.iteratedFDeriv_comp_right sf z (by simp : (i:ℕ∞ω) ≤ ∞)]
  have bound := (iteratedFDeriv ℝ i F (A z)).norm_compContinuousLinearMap_le (fun _ => A)
  apply (mul_le_mul_of_nonneg_left bound (pow_nonneg wp.le _)).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_comm ‖iteratedFDeriv ℝ i F (A z)‖,←mul_assoc]
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos wp] at scaled
  rw [show w^i*‖A‖^i=(w*‖A‖)^i by rw [mul_pow]]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) scaled)).trans ?_
  unfold F
  rw [iteratedFDeriv_comp_add_left]
  exact price i hi _

#print axioms freshRadial_swept_cutoff
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
