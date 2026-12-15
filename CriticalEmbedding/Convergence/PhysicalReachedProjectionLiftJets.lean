import CriticalEmbedding.Convergence.PhysicalReachedFoldedEnvelope

/-! A single, differentiably varying lift of all stress directions onto
the central kernel.  Its cost uses the already purchased projection jets;
it does not require a chosen differentiable frame of that kernel. -/
noncomputable section
open Set Function Module Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Classical
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.Phase1 GlobalEmbedding.Continuation Endpoint Endpoint.PrimaryGaussianTransport
  SignedPencils.P04 GlobalEmbedding.Upgrade NewBatch01 NewBatch06 NewBatch09
open Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalMetricBudget Installation.TerminalShapeBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}

private theorem proj_drift_lower (A : S →L[ℝ] S) (small : ‖A‖ ≤ 1/2) (t : S) :
    ‖t‖ ≤ 2 * ‖t + A t‖ := by
  have read := (A.le_opNorm t).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have h := norm_sub_le (t+A t) (A t)
  rw [add_sub_cancel_right] at h
  linarith only [read,h]

/-- On any open collar where the moving and marked projections are
within 1/2, a square inverse moves the lift into the central kernel.
The bound is for the whole moving operator, through every booked order. -/
theorem projection_lift_jets (N : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b : Pos} {O Z : Set X},
      IsOpen O → Z ⊆ O → ∀ (P : X → S →L[ℝ] S) (c : X), c ∈ Z →
      (∀ x ∈ O, ∀ t, P x (P x t) = P x t) →
      ForcingJet N b O Z P C →
      (∀ x ∈ O, ‖P x - P c‖ ≤ 1/2) →
      ∃ L : X → S →L[ℝ] S, ForcingJet N b O Z L K ∧
        ∀ x ∈ O, ∀ t, P c (L x t) = L x t ∧ P x (L x t) = P x t ∧
          ‖L x t‖ ≤ 2*‖P x t‖ ∧
          ‖L x t - P x t‖ ≤ 2*‖P x - P c‖*‖P x t‖ := by
  let M := 1+(C+C)
  let a : ℝ := 1/4
  let price := (2:ℝ)^N*M*slowInverseMajorant a⁻¹ ((2:ℝ)^N*M^2) N
  have ha : 0 < a := by norm_num [a]
  have hm : 0 ≤ M := by dsimp only [M]; positivity
  have hp : 0 ≤ price := mul_nonneg (mul_nonneg (by positivity) hm)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr ha.le) (by positivity) N)
  refine ⟨(2:ℝ)^N*price*C,by positivity,?_⟩
  intro b O Z op sub P c hc idem paid closeness
  let T := fun x ↦ P x - P c
  let H := fun x ↦ ContinuousLinearMap.id ℝ S + T x
  have pc : ‖P c‖ ≤ C := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.budget.2.2 0 (Nat.zero_le _) c hc
  have jets : ForcingJet N b O Z H M :=
    ForcingJet.add op sub
      ((ForcingJet.const (ContinuousLinearMap.id ℝ S)).increase ContinuousLinearMap.norm_id_le)
      (ForcingJet.sub op sub paid ((ForcingJet.const (P c)).increase pc))
  have low (x) (hx : x ∈ O) (t) : ‖t‖ ≤ 2*‖H x t‖ :=
    proj_drift_lower (T x) (closeness x hx) t
  have inj (x) (hx : x ∈ O) : Injective (H x) := by
    intro u v e
    have z := low x hx (u-v)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at z
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm z (norm_nonneg _)))
  have floor (x) (hx : x ∈ Z) (t) : a * ‖t‖^2 ≤ ‖H x t‖^2 := by
    have squared := pow_le_pow_left₀ (norm_nonneg t) (low x (sub hx) t) 2
    dsimp only [a]
    linarith only [squared]
  let R := fun x ↦ freeGramRightInverse (H x)
  let J := fun x ↦ (R x).adjoint
  obtain ⟨regular,cost⟩ := actual_freeGramRightInverse_slow_jets_on_samples H O Z
    op sub jets.smooth inj N b a M b.property ha hm floor jets.budget.2.2
  let adj : (S →L[ℝ] S) →L[ℝ] (S →L[ℝ] S) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := S) (F := S)).toContinuousLinearEquiv.toContinuousLinearMap
  have sj : ContDiffOn ℝ ∞ J O := adj.contDiff.comp_contDiffOn regular
  have jc : ForcingJet N b O Z J price :=
    ⟨sj,sj.of_le (by simp),hp,actual_adjoint_slow_jets R N b price Z cost⟩
  have right (x) (hx : x ∈ O) (t) : H x (J x t) = t := by
    have rev : (H x).adjoint.comp (R x) = ContinuousLinearMap.id ℝ S := by
      apply ContinuousLinearMap.ext
      intro u
      exact (frame_gram_positive_invertible (H x) (inj x hx)).2.2.self_apply_inverse u
    have left := congrArg (fun A : S →L[ℝ] S ↦ A.adjoint) rev
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_id] at left
    have onto : Surjective (H x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (H x).toLinearMap) rfl).1 (inj x hx)
    obtain ⟨u,rfl⟩ := onto t
    exact congrArg (H x) (show J x (H x u) = u from DFunLike.congr_fun left u)
  let L := fun x ↦ (J x).comp (P x)
  refine ⟨L,ForcingJet.bilinear op sub (ContinuousLinearMap.compL ℝ S S S)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) jc paid,?_⟩
  intro x hx t
  let v := L x t
  have inv : H x v = P x t := right x hx (P x t)
  have bound := low x hx v
  rw [inv] at bound
  change v + (P x v - P c v) = P x t at inv
  have eq : v - P c v = P x t - P x v := by rw [←inv]; abel
  have fixed : P x (v-P c v) = v-P c v := by
    rw [eq,map_sub,idem x hx,idem x hx]
  have lost : P c (v-P c v) = 0 := by rw [map_sub,idem c (sub hc),sub_self]
  have diff : T x (v-P c v) = v-P c v := by
    change P x (v-P c v) - P c (v-P c v) = _
    rw [fixed,lost,sub_zero]
  have central : P c v = v := by
    have aux := ((T x).le_opNorm (v-P c v)).trans
      (mul_le_mul_of_nonneg_right (closeness x hx) (norm_nonneg _))
    rw [diff] at aux
    apply Eq.symm
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (le_antisymm (by linarith only [aux]) (norm_nonneg _))
  have exactRead : P x v = P x t := by
    rw [central] at inv
    exact (show P x v = v + (P x v-v) by abel).trans inv
  refine ⟨central,exactRead,bound,?_⟩
  have moved : v-P x t = -(T x v) := by
    change v - P x t = -(P x v - P c v)
    rw [central,exactRead]; abel
  change ‖v-P x t‖ ≤ _
  rw [moved,norm_neg]
  exact ((T x).le_opNorm v).trans ((mul_le_mul_of_nonneg_left bound (norm_nonneg (T x))).trans
    (le_of_eq (by dsimp only [T]; ring)))

#print axioms projection_lift_jets

/-- A complete paid disk, not merely a selected point: both prices are
chosen from the two row scales before the cover and the centre. -/
theorem projection_lift_on_ball {q : ℕ}
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ t : S, t ≠ 0 → 0 < met t t)
    (N : ℕ) (low high R : ℝ) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (b : Pos) (O : Set X) (B : X → S →L[ℝ] E q) (o c : X) (w r : ℝ),
      let Z := Metric.closedBall o r
      let P := fun x ↦ metricKernelProjection met (B x)
      IsOpen O → Z ⊆ O → c ∈ Z → r ≤ 16*w → C*(32*w) ≤ 1/4 →
      ContDiffOn ℝ ∞ B O → (∀ x ∈ O, Surjective (B x)) →
      (∀ x ∈ Z, ‖iteratedFDeriv ℝ 1 B x‖ ≤ low) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Z, (b:ℝ)^k * ‖iteratedFDeriv ℝ k B x‖ ≤ high) →
      (∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
        (B x)‖ ≤ R) →
      ∃ (U : Set X) (L : X → S →L[ℝ] S), IsOpen U ∧ Z ⊆ U ∧ U ⊆ O ∧
        ForcingJet N b U Z L K ∧
        ∀ x ∈ Z, ∀ t, L x t ∈ (B c).ker ∧ P x (L x t) = P x t ∧
          ‖L x t‖ ≤ 2*‖P x t‖ ∧
          ‖L x t - P x t‖ ≤ 2*(C*‖x-c‖)*‖P x t‖ := by
  obtain ⟨C,hC,slow⟩ := exists_physical_projection_positive_jet_price (n:=n) (q:=q) met positive low R 1
  obtain ⟨A,hA,fast⟩ := exists_physical_projection_positive_jet_price (n:=n) (q:=q) met positive high R N
  obtain ⟨K,hK,build⟩ := projection_lift_jets (n:=n) (S:=S) N A hA
  refine ⟨C,K,hC,hK,?_⟩
  intro b O B o c w r Z P op inside hc room tiny smooth onto first rows inv
  have slowJet : ForcingJet 1 ⟨1,zero_lt_one⟩ O Z P C := by
    refine slow ⟨1,zero_lt_one⟩ O Z B op inside onto smooth ?_ inv
    intro k hk h1 x hx
    have same : k = 1 := by omega
    subst k
    simpa only [one_pow,one_mul] using first x hx
  have highJet : ForcingJet N b O Z P A := fast b O Z B op inside onto smooth rows inv
  have dP (x) (hx : x ∈ Z) : DifferentiableAt ℝ P x :=
    (slowJet.smooth.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp)
  have cost (x) (hx : x ∈ Z) : ‖fderiv ℝ P x‖ ≤ C := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using slowJet.budget.2.2 1 le_rfl x hx
  have drift (x) (hx : x ∈ Z) : ‖P x - P c‖ ≤ C*‖x-c‖ :=
    (convex_closedBall o r).norm_image_sub_le_of_norm_fderiv_le dP cost hc hx
  let U := {x ∈ O | ‖P x - P c‖ < 1/2}
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have cont : ContinuousAt (fun z ↦ ‖P z - P c‖) x :=
      ((slowJet.smooth.continuousOn.continuousAt (op.mem_nhds hx.1)).sub continuousAt_const).norm
    exact inter_mem (op.mem_nhds hx.1) (cont.preimage_mem_nhds (Iio_mem_nhds hx.2))
  have roomU : U ⊆ O := fun _ h ↦ h.1
  have cov : Z ⊆ U := by
    intro x hx
    have spatial : ‖x-c‖ ≤ 32*w := by
      rw [←dist_eq_norm]
      have hh := Metric.mem_closedBall.mp hx
      have hh' := Metric.mem_closedBall.mp hc
      have tri := dist_triangle x o c
      rw [dist_comm o c] at tri
      linarith only [tri,room,hh,hh']
    have small := (drift x hx).trans ((mul_le_mul_of_nonneg_left spatial hC).trans tiny)
    exact ⟨inside hx,small.trans_lt (by norm_num)⟩
  have idem (x) (hx : x ∈ U) (t) : P x (P x t) = P x t :=
    metricKernelProjection_of_mem met (B x) _ (metricKernelProjection_mem met positive (B x) (onto x hx.1) t)
  have restricted : ForcingJet N b U Z P A :=
    ⟨highJet.smooth.mono roomU,highJet.budget.1.mono roomU,highJet.budget.2⟩
  obtain ⟨L,paid,hit⟩ := build openU cov P c hc idem restricted (fun _ h ↦ h.2.le)
  refine ⟨U,L,openU,cov,roomU,paid,?_⟩
  intro x hx t
  obtain ⟨fixed,lift,bound,moved⟩ := hit x (cov hx) t
  refine ⟨?_,lift,bound,moved.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (drift x hx) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))⟩
  rw [←fixed]
  exact metricKernelProjection_mem met positive (B c) (onto c (inside hc)) (L x t)

#print axioms projection_lift_on_ball
end CriticalEmbedding.Convergence.ReachedNormal
end
