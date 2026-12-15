import CriticalEmbedding.Feedback.FourthPrepaidObservation

/-! Recover the full moving fourth defect from the signed jets on the center kernel. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeFourthDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeFourthChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeFourthChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» J F Cut M : Type*} {S : Type} {n q : ℕ} [DecidableEq κ] [DecidableEq Cut]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype J] [DecidableEq J] [Fintype «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}



section Frozen
variable {v : {c : ℝ // 0 < c}} {O Z : Set (E n)} {P : E n → S →L[ℝ] S} {T : E n → StrongDual ℝ S}
    {z : E n} {N : ℕ} {a b : ℝ}

/-- Reading a jet at every *constant* stress gives the actual dual norm, without a dimension loss. -/
private theorem dual_from_constant_reads {k : ℕ}
    (smooth : ContDiffAt ℝ k T z) (nn : 0 ≤ a)
    (reads : ∀ q, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y ↦ T y q) z‖ ≤ a * ‖q‖) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k T z‖ ≤ a := by
  let R := iteratedFDeriv ℝ k T z
  have pos : 0 ≤ (v:ℝ)^k := pow_nonneg v.property.le _
  have norm : ‖((v:ℝ)^k) • R‖ ≤ a := by
    apply ContinuousMultilinearMap.opNorm_le_bound nn
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro q
    let L : StrongDual ℝ S →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ q
    have bound : (v:ℝ)^k * ‖L.compContinuousMultilinearMap R‖ ≤ a * ‖q‖ := by
      have r : (v:ℝ)^k * ‖iteratedFDeriv ℝ k (L ∘ T) z‖ ≤ a * ‖q‖ := reads q
      rw [L.iteratedFDeriv_comp_left smooth le_rfl] at r
      exact r
    change ‖((v:ℝ)^k) • ((L.compContinuousMultilinearMap R) u)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg pos]
    exact (mul_le_mul_of_nonneg_left ((L.compContinuousMultilinearMap R).le_opNorm u) pos).trans
      ((show (v:ℝ)^k * (‖L.compContinuousMultilinearMap R‖ * ∏ i, ‖u i‖) =
          ((v:ℝ)^k * ‖L.compContinuousMultilinearMap R‖) * ∏ i, ‖u i‖ by ring).le.trans
        ((mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ ∏ i, ‖u i‖)).trans_eq (by ring)))
  rwa [norm_smul,Real.norm_of_nonneg pos] at norm

/-- At order k the k-th derivative of T drops out, even at the last paid derivative:
the right-hand factor vanishes at the center, not on an artificial neighborhood. -/
private theorem no_top_charge {k : ℕ}
    (op : IsOpen O) (hit : z ∈ O) (smooth : ContDiffOn ℝ ∞ T O)
    (p : ForcingJet N v O Z P b) (hz : z ∈ Z) (grade : k ≤ N)
    (nn : 0 ≤ a)
    (prior : ∀ i < k, (v:ℝ)^i * ‖iteratedFDeriv ℝ i T z‖ ≤ a) :
    (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y ↦ (T y).comp (P y - P z)) z‖ ≤
      (2:ℝ)^k * a * b := by
  let H : X → S →L[ℝ] S := P - (fun _ ↦ P z)
  have reg : ContDiffOn ℝ ∞ H O := p.smooth.sub contDiffOn_const
  have pp : 0 ≤ b := p.budget.2.1
  have bound := (ContinuousLinearMap.compL ℝ S S ℝ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    smooth reg op.uniqueDiffOn hit (n:=k) (by simp) (ContinuousLinearMap.norm_compL_le ℝ S S ℝ)
  simp only [iteratedFDerivWithin_of_isOpen _ op hit] at bound
  refine (mul_le_mul_of_nonneg_left bound (pow_nonneg v.property.le _)).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * a * b := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have lower := Finset.mem_range.mp hi
      by_cases same : i = k
      · subst i
        have zero : H z = 0 := by simp [H]
        rw [Nat.sub_self,norm_iteratedFDeriv_zero,zero,norm_zero,mul_zero,mul_zero]
        positivity
      have lt : i < k := by omega
      have nonzero : k-i ≠ 0 := by omega
      have dp : (v:ℝ)^(k-i) * ‖iteratedFDeriv ℝ (k-i) H z‖ ≤ b := by
        have rp : ContDiffAt ℝ (k-i:ℕ) P z :=
          (p.smooth.contDiffAt (op.mem_nhds hit)).of_le (by simp)
        unfold H
        rw [iteratedFDeriv_sub_apply rp contDiffAt_const,iteratedFDeriv_const_of_ne nonzero (P z),
          Pi.zero_apply,sub_zero]
        exact p.budget.2.2 (k-i) (by omega) z hz
      have power : (v:ℝ)^k = (v:ℝ)^i * (v:ℝ)^(k-i) := by rw [← pow_add, Nat.add_sub_of_le lt.le]
      calc
        _ = (k.choose i:ℝ) * ((v:ℝ)^i * ‖iteratedFDeriv ℝ i T z‖) *
          ((v:ℝ)^(k-i) * ‖iteratedFDeriv ℝ (k-i) H z‖) := by rw [power]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (prior i lt) (by positivity))
          dp (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose k

def frozenPrice (N : ℕ) (a b : ℝ) := a*b*(1 + (2:ℝ)^N*b)^N

/-- The scalar tests stay in the *fixed* kernel at z. The moving extension is
the residual's own projection; no choice of local smooth frames is required. -/
theorem moving_dual_of_frozen_reads
    (op : IsOpen O) (inside : Z ⊆ O) (smooth : ContDiffOn ℝ ∞ T O)
    (paid : ForcingJet N v O Z P b) (nn : 0 ≤ a)
    (retract : ∀ y ∈ O, (T y).comp (P y) = T y)
    (tests : ∀ z ∈ Z, ∀ q, P z q = q →
      ∀ k ≤ N, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (fun y ↦ T y q) z‖ ≤ a * ‖q‖)
    (idem : ∀ z ∈ Z, ∀ q, P z (P z q) = P z q) :
    ForcingJet N v O Z T (frozenPrice N a b) := by
  have pb : 0 ≤ b := paid.budget.2.1
  refine ⟨smooth,smooth.of_le (by simp),by unfold frozenPrice; positivity,?_⟩
  intro k hk z hz
  have hit := inside hz
  let L := fun y ↦ (T y).comp (P z)
  let W := fun y ↦ (T y).comp (P y - P z)
  have sL : ContDiffOn ℝ ∞ L O := smooth.clm_comp contDiffOn_const
  have sW : ContDiffOn ℝ ∞ W O := smooth.clm_comp (paid.smooth.sub contDiffOn_const)
  have split : T =ᶠ[𝓝 z] L + W := by
    filter_upwards [op.mem_nhds hit] with y hy
    change T y = (T y).comp (P z) + (T y).comp (P y - P z)
    apply ContinuousLinearMap.ext
    intro q
    have fixed : T y (P y q) = T y q := DFunLike.congr_fun (retract y hy) q
    change T y q = T y (P z q) + T y (P y q - P z q)
    rw [map_sub, fixed]
    abel
  have projected : ‖P z‖ ≤ b := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      paid.budget.2.2 0 (Nat.zero_le _) z hz
  have base (i : ℕ) (hi : i ≤ N) : (v:ℝ)^i * ‖iteratedFDeriv ℝ i L z‖ ≤ a*b := by
    refine dual_from_constant_reads ((sL.contDiffAt (op.mem_nhds hit)).of_le (by simp))
      (mul_nonneg nn pb) ?_
    intro q
    refine (tests z hz (P z q) (idem z hz q) i hi).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (((P z).le_opNorm q).trans (mul_le_mul_of_nonneg_right projected (norm_nonneg q))) nn
  let h := 1 + (2:ℝ)^N * b
  have h1 : 1 ≤ h := le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ h := zero_le_one.trans h1
  have step (i : ℕ) (hi : i ≤ N) (B : ℝ) (Bp : 0 ≤ B)
      (prior : ∀ j < i, (v:ℝ)^j * ‖iteratedFDeriv ℝ j T z‖ ≤ B) :
      (v:ℝ)^i * ‖iteratedFDeriv ℝ i T z‖ ≤ a*b + (2:ℝ)^i*B*b := by
    have l : ContDiffAt ℝ i L z := (sL.contDiffAt (op.mem_nhds hit)).of_le (by simp)
    have w : ContDiffAt ℝ i W z := (sW.contDiffAt (op.mem_nhds hit)).of_le (by simp)
    rw [(split.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_add_apply l w]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg v.property.le _)).trans ?_
    rw [mul_add]
    exact add_le_add (base i hi) (no_top_charge op hit smooth paid hz hi Bp prior)
  have allOrders (i : ℕ) (hi : i ≤ N) :
      ∀ j ≤ i, (v:ℝ)^j * ‖iteratedFDeriv ℝ j T z‖ ≤ a*b*h^i := by
    induction i with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa using step 0 hi 0 le_rfl (fun t ht ↦ (Nat.not_lt_zero t ht).elim)
    | succ i ih =>
      have lower := ih (by omega)
      intro j hj
      by_cases old : j ≤ i
      · exact (lower j old).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1 (Nat.le_succ _)) (by positivity))
      obtain rfl : j = i+1 := by omega
      refine (step (i+1) hi _ (by positivity : 0 ≤ a*b*h^i)
        (fun t ht ↦ lower t (by omega))).trans ?_
      calc
        _ ≤ a*b*h^i + (2:ℝ)^N*(a*b*h^i)*b :=
          add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (by positivity)) pb)
        _ = a*b*h^(i+1) := by rw [pow_succ]; unfold h; ring
  exact allOrders N le_rfl k hk
end Frozen

section Physical
variable {k : ℕ} (L : MixedPhysicalSite κ «ι» n M) (o : «ι») (R : NormalMeanChart S k L.G (L.chart o) L.slope)
  (U : MixedPhysicalWeight κ n M) (V Z : QuarticWeight n M)
local notation "proj₀" => (fun y ↦ metricKernelProjection (R.metric y) (R.row y))
local notation "stress₀" => fourthForce R U.weight V Z

/-- Unrestricted signs. A single physical covector is evaluated on each moving
kernel projection, including columns with all three velocities oscillating. -/
def signedRow (χ : M → ℝ) (y : X) : StrongDual ℝ S :=
  (χ ((L.chart o).symm y) • (stress₀ y)).comp (proj₀ y)

theorem signedRow_jet {N : ℕ} {v : Pos} {a b : ℝ}
    (χ : M → ℝ) (nn : 0 ≤ a)
    (source : ContDiffOn ℝ ∞ (fun y ↦ χ ((L.chart o).symm y) • stress₀ y) R.domain)
    (proj : WeightedJetBound N v R.support proj₀ b)
    (reads : ∀ z ∈ R.support, ∀ q ∈ (R.row z).ker, ∀ i ≤ N,
      (v:ℝ)^i * ‖iteratedFDeriv ℝ i (fun y ↦
        χ ((L.chart o).symm y) * stress₀ y (R.kernelPart y q)) z‖ ≤ a * ‖q‖) :
    ForcingJet N v R.domain R.support (signedRow L o R U V Z χ) (frozenPrice N a b) := by
  have ps : ContDiffOn ℝ ∞ proj₀ R.domain :=
    contDiffOn_metricKernelProjection R.metric R.row R.metricSmooth R.rowSmooth R.positive R.onto
  have row : ForcingJet N v R.domain R.support proj₀ b := ⟨ps,ps.of_le (by simp),proj⟩
  have fixed (y : X) (hy : y ∈ R.domain) (q : S) :
      proj₀ y (proj₀ y q) = proj₀ y q :=
    metricKernelProjection_of_mem _ _ _ (R.kernelPart_mem hy q)
  apply moving_dual_of_frozen_reads R.openDomain R.buffered (source.clm_comp ps) row nn
  · intro y hy
    apply ContinuousLinearMap.ext
    intro q
    change (χ ((L.chart o).symm y) • (stress₀ y)) (proj₀ y (proj₀ y q)) =
      (χ ((L.chart o).symm y) • (stress₀ y)) (proj₀ y q)
    rw [fixed y hy q]
  · intro z hz q fixedQ i hi
    have mem : q ∈ (R.row z).ker := fixedQ ▸
      (show proj₀ z q ∈ (R.row z).ker from R.kernelPart_mem (R.buffered hz) q)
    exact reads z hz q mem i hi
  · exact fun z hz q ↦ fixed z (R.buffered hz) q


local notation "chart₀" => (L.chart o)
local notation "reader₀" => normalMeanStressReader R.stress

def ownerObserverPrice (J : ℕ) (c : ℝ) : ℝ :=
  forcingTransitionPrice (L.transition J) J * (‖reader₀‖*c)

/-- Every observer sees the push-forward of the *same* physical residual
on a germ. The chart Jacobian is differentiated in the jet budget. -/
theorem signed_observed {J : ℕ} {v : Pos} (hv : (v:ℝ) ≤ 1)
    (χ : M → ℝ) {c : ℝ}
    (window : (L.chart o).symm '' R.support ⊆ L.window o)
    (supp : tsupport χ ⊆ (L.chart o).symm '' R.support)
    (jet : ForcingJet J v R.domain R.support (signedRow L o R U V Z χ) c)
    (b : «ι») (z : X) (hz : z ∈ L.obs b) (u w : X) :
    let fee := activeCap χ (ownerObserverPrice L o R J c) ((L.chart b).symm z)
    ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
      ForcingJet J v O {z} (fun y ↦ χ ((L.chart b).symm y) * fourthProjection L o R U V Z b u w y)
        (fee * (‖u‖ * ‖w‖)) := by
  classical
  intro fee
  let ob := L.chart b
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) (L.center b) L.scale hz
  by_cases live : ob.symm z ∈ tsupport χ
  swap
  · have germ := (notMem_tsupport_iff_eventuallyEq.mp live).comp_tendsto
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds target))
    obtain ⟨O,sub,op,hit⟩ := mem_nhds_iff.mp germ
    have zero : fee = 0 := by unfold fee activeCap; exact if_neg live
    rw [zero,zero_mul]
    refine ⟨O,op,hit,ForcingJet.congr op (Set.singleton_subset_iff.mpr hit) ForcingJet.zero ?_⟩
    intro y hy
    change χ (ob.symm y) * fourthProjection L o R U V Z b u w y = 0
    rw [show χ (ob.symm y) = 0 from sub hy,zero_mul]
  have feeEq : fee = ownerObserverPrice L o R J c := by unfold fee activeCap; exact if_pos live
  rw [feeEq]
  obtain ⟨x,hx,same⟩ := supp live
  let e := L.chart o
  have xd := R.buffered hx
  have xt := R.inside xd
  have hs : ob.symm z ∈ e.source := same ▸ e.map_target xt
  let g := (e : M → X) ∘ (ob.symm : X → M)
  have gx : g z = x := by change e (ob.symm z) = x; rw [← same]; exact e.right_inv xt
  let O := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have opO : IsOpen O := ob.isOpen_inter_preimage_symm e.open_source
  have he : e ∈ maximalAtlas IM ∞ M := nativeChart_mem_maximalAtlas (L.atlas.smoothChart o) _ _
  have reg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn he
    (nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) _ _)
  let W := O ∩ g ⁻¹' R.domain
  have openW : IsOpen W := reg.continuousOn.isOpen_inter_preimage opO R.openDomain
  have mem : z ∈ W := ⟨⟨target,hs⟩,by change g z ∈ R.domain; rw [gx]; exact xd⟩
  have one : ({z}:Set X) ⊆ W := Set.singleton_subset_iff.mpr mem
  have maps : MapsTo g W R.domain := fun _ hy ↦ hy.2
  have sampled : g '' {z} ⊆ R.support := by
    rw [Set.image_singleton,gx]
    exact Set.singleton_subset_iff.mpr hx
  have form := ForcingJet.linear R.openDomain R.buffered (reader₀) jet
  have onlyCenter : ForcingJet J v R.domain (g '' {z})
      (reader₀ ∘ signedRow L o R U V Z χ) (‖reader₀‖*c) :=
    ⟨form.smooth,form.budget.1,form.budget.2.1,fun i hi y hy ↦ form.budget.2.2 i hi y (sampled hy)⟩
  have transition := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J
  have nn : 0 ≤ (L.transition J : ℝ) := zero_le_one.trans (by exact_mod_cast transition.1)
  have paid := ForcingJet.pullback R.openDomain openW one g (reg.mono Set.inter_subset_left) maps
    hv (L.transition J) nn (by
      intro y hy p h1 h2
      have hyz : y = z := Set.mem_singleton_iff.mp hy
      subst y
      exact transition.2 L.center L.scale L.smallScale o b z hz (window ⟨x,hx,same⟩) p h1 (by omega)) onlyCenter
  refine ⟨W,openW,mem,ForcingJet.congr openW one (paid.bilinear_component openW one u w) ?_⟩
  intro y hy
  let q := R.stress.symm (symmetricSquareProduct X (fderiv ℝ g y u) (fderiv ℝ g y w))
  change χ (ob.symm y) * fourthProjection L o R U V Z b u w y =
    χ (e.symm (g y)) * fourthForce R U.weight V Z (g y) (R.kernelPart (g y) q)
  have samePoint : e.symm (g y) = ob.symm y := e.left_inv hy.1.2
  have dp : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  rw [samePoint,signed_displaced_force R he L.demand U V Z (pow_pos dp 3) (maps hy)] <;> rfl

end Physical

theorem observed_residual_from_owner_jets {N k : ℕ} {v : Pos} {C : ℝ}
    (L : Site) (U : Weight) (V Z : QuarticWeight n M)
    (R : ∀ o, NormalMeanChart S k L.G (L.chart o) L.slope)
    (χ : «ι» → M → ℝ) (c : «ι» → ℝ) (hv : (v:ℝ) ≤ 1)
    (inside : ∀ o, tsupport (χ o) ⊆ (L.chart o).symm '' (R o).support)
    (window : ∀ o, (L.chart o).symm '' (R o).support ⊆ L.window o)
    (jet : ∀ o, ForcingJet N v (R o).domain (R o).support (signedRow L o (R o) U V Z (χ o)) (c o))
    (b : «ι») (z : X) (hz : z ∈ L.obs b)
    (paid : (∑ i, activeCap (χ i) (ownerObserverPrice L i (R i) N (c i)) ((L.chart b).symm z)) ≤ C)
    (j : ℕ) (hj : j ≤ N) (u w : X) :
    Nonempty (QuarticComponentJet (fun y ↦ ∑ i, χ i ((L.chart b).symm y) *
      fourthProjection L i (R i) U V Z b u w y) z j v (C * (‖u‖ * ‖w‖))) := by
  classical
  let p := fun i ↦ activeCap (χ i) (ownerObserverPrice L i (R i) N (c i)) ((L.chart b).symm z)
  let f := fun i y ↦ χ i ((L.chart b).symm y) * fourthProjection L i (R i) U V Z b u w y
  have each (i : «ι») : ∃ W : Set X, IsOpen W ∧ z ∈ W ∧
      ForcingJet N v W {z} (f i) (p i * (‖u‖ * ‖w‖)) :=
    signed_observed L i (R i) U V Z hv (χ i) (window i) (inside i) (jet i) b z hz u w
  choose W opened hit full using each
  let O := ⋂ i, W i
  have op : IsOpen O := isOpen_iInter_of_finite opened
  have mem : z ∈ O := Set.mem_iInter.mpr hit
  have sub (i : «ι») : O ⊆ W i := Set.iInter_subset _ i
  have joint := ForcingJet.sum op (Set.singleton_subset_iff.mpr mem) Finset.univ f
    (fun i ↦ p i * (‖u‖ * ‖w‖))
    (fun i _ ↦ ⟨(full i).smooth.mono (sub i),(full i).budget.1.mono (sub i),
      (full i).budget.2⟩)
  refine ⟨⟨Set.univ,isOpen_univ,Set.mem_univ z,
    ((joint.smooth.contDiffAt (op.mem_nhds mem)).of_le (by simp)).contDiffWithinAt,?_⟩⟩
  rw [iteratedFDerivWithin_univ]
  have sum := joint.budget.2.2 j hj z rfl
  rw [← Finset.sum_mul] at sum
  exact sum.trans (mul_le_mul_of_nonneg_right paid (by positivity))
#print axioms moving_dual_of_frozen_reads
#print axioms signedRow_jet
#print axioms signed_observed
#print axioms observed_residual_from_owner_jets
end CriticalEmbedding.Convergence.FourthPolarization
