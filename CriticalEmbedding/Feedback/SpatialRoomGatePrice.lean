import CriticalEmbedding.Feedback.SpatialRoomGates
import CriticalEmbedding.Feedback.SpatialObserverWindow

/-! Uniform finite-order prices on the actual nested gates. The chart
comparison is taken only on the fixed compact intersection of the grid
observation and the physical owner collar. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

private theorem receiverBump_jet (n i N : ℕ) :
    ∃ C : ℝ≥0, ∀ z k, k ≤ N →
      ‖iteratedFDeriv ℝ k (receiverBump n i : CriticalEmbedding.E n → ℝ) z‖ ≤ (C:ℝ) := by
  let η := receiverBump n i
  obtain ⟨d,hd,bounds⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    η.hasCompactSupport isOpen_univ (Set.subset_univ _) (η : CriticalEmbedding.E n → ℝ) η.contDiff.contDiffOn
  let F := ∑ k ∈ Finset.range (N+1), d k
  have nn : 0 ≤ F := Finset.sum_nonneg fun k _ ↦ hd k
  refine ⟨⟨F,nn⟩,?_⟩
  intro z k hk
  change ‖iteratedFDeriv ℝ k (η : CriticalEmbedding.E n → ℝ) z‖ ≤ F
  by_cases active : z ∈ tsupport (η : CriticalEmbedding.E n → ℝ)
  · exact (bounds k z active).trans
      (Finset.single_le_sum (fun l _ ↦ hd l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
  rw [eq.eq_of_nhds]
  change ‖iteratedFDeriv ℝ k (fun _ : CriticalEmbedding.E n ↦ (0:ℝ)) z‖ ≤ F
  rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
  exact nn

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}
  (rim : MaterialPhaseCollar ag window)

private theorem gate_inner_bound
    {N : ℕ} {T : ℝ} (one : 1 ≤ T) (b : Pos) (small : (b:ℝ) ≤ 1)
    (c z : CriticalEmbedding.E n)
    (g : CriticalEmbedding.E n → CriticalEmbedding.E n)
    (reg : ContDiffAt ℝ ∞ g z)
    (tr : ∀ j, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j g z‖ ≤ T^j) :
    let row := (b:ℝ)⁻¹ • (g - fun _ ↦ c)
    ∀ j, 1 ≤ j → j ≤ N → ∀ x ∈ ({z} : Set (CriticalEmbedding.E n)),
      (b:ℝ)^j*‖iteratedFDeriv ℝ j row x‖ ≤ T^N := by
  intro row j hj hn x hx
  rw [mem_singleton_iff.mp hx]
  have differentiable : ContDiffAt ℝ (j : ℕ∞ω) g z := reg.of_le (by simp)
  unfold row
  rw [iteratedFDeriv_const_smul_apply (a := (b:ℝ)⁻¹) (f := g - fun _ ↦ c)
    (differentiable.sub (contDiffAt_const (c:=c))),
    iteratedFDeriv_sub_apply (f:=g) (g:=fun _ ↦ c) differentiable contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0) c,
    Pi.zero_apply,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.2),← mul_assoc]
  have scale : (b:ℝ)^j * (b:ℝ)⁻¹ ≤ 1 := by
    have less := pow_le_pow_of_le_one b.2.le small hj
    rw [pow_one] at less
    exact (mul_le_mul_of_nonneg_right less (inv_nonneg.mpr b.2.le)).trans_eq (mul_inv_cancel₀ b.2.ne')
  exact (mul_le_of_le_one_left (norm_nonneg _) scale).trans
    ((tr j hj hn).trans (pow_le_pow_right₀ one hn))

private theorem MaterialPhaseCollar.receiver_price (i N : ℕ) :
    ∃ C : ℝ≥0, ∀ (center : idx → CriticalEmbedding.E n) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (o a : idx) (c : CriticalEmbedding.E n) (b : Pos), (b:ℝ) ≤ 1 →
      let e := ag.nativeCharts center s o
      let u := ag.nativeCharts center s a
      let W := closedBall c (materialGridRadius n b)
      W ⊆ ag.observationSet center s o → e.symm '' W ⊆ rim.body a →
      ForcingJet N b univ univ (receiverGate e u c b i) C := by
  let K := fun o a ↦ ag.chart a '' (ag.observationBody o ∩ rim.body a)
  have compact (o a) : IsCompact (K o a) :=
    ((ag.compact_observationBody o).inter_right (rim.compact a).isClosed).image_of_continuousOn
      ((ag.chart a).continuousOn.mono (fun _ hx ↦ rim.inChart a hx.2))
  have sub (o a) : K o a ⊆ (ag.chart a).target ∩ (ag.chart a).symm ⁻¹' (ag.chart o).source := by
    rintro _ ⟨x,⟨hx,ha⟩,rfl⟩
    have src := rim.inChart a ha
    exact ⟨(ag.chart a).map_source src,by
      simpa only [mem_preimage,(ag.chart a).left_inv src] using ag.observationBody_subset_source o hx⟩
  obtain ⟨T,one,power⟩ := exists_finite_nativeTransition_power_bound ag.chart ag.smoothChart K compact sub N
  let η := receiverBump n i
  obtain ⟨F,outer⟩ := receiverBump_jet n i N
  obtain ⟨C,hC,buy⟩ := ForcingJet.exists_weighted_composition_price (n:=n)
    (η : CriticalEmbedding.E n → ℝ) N F (T^N) F.2
  refine ⟨⟨C,hC⟩,?_⟩
  intro center s hs o a c b small e u W obs held
  have atlas (l) : ag.nativeCharts center s l ∈ maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart l) (center l) s
  have target : W ⊆ e.target :=
    obs.trans (nativeOuterCutoff_support_in_chart (ag.supportCutoff o) (center o) s)
  have inside : e.symm '' W ⊆ u.source := fun _ h ↦ rim.inChart a (held h)
  obtain ⟨smooth,_,body,back,_⟩ := receiverGate_geometry e u c b (atlas o) (atlas a) target inside
  let gate := receiverGate e u c b i
  let O := u.target ∩ (u.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
  let g := (e : M → CriticalEmbedding.E n) ∘ (u.symm : CriticalEmbedding.E n → M)
  let row := (b:ℝ)⁻¹ • (g - fun _ ↦ c)
  have sg : ContDiffOn ℝ ∞ g O := maximalTransition_contDiffOn (atlas o) (atlas a)
  have opened : IsOpen O := u.isOpen_inter_preimage_symm e.open_source
  have sr : ContDiffOn ℝ ∞ row O := (sg.sub (contDiffOn_const (c:=c))).const_smul (b:ℝ)⁻¹
  refine ⟨(smooth i).contDiffOn,(smooth i).contDiffOn.of_le (by simp),hC,?_⟩
  intro k hk z _
  by_cases live : z ∈ tsupport gate
  · have raw : u.symm z ∈ e.symm '' W := back i ⟨z,live,rfl⟩
    have here : z ∈ u.target := by
      obtain ⟨x,hx,rfl⟩ := body i live
      exact u.map_source (inside hx)
    have seen : u.symm z ∈ ag.observationBody o := by
      obtain ⟨y,hy,eq⟩ := raw
      have hz : y ∈ tsupport (nativeOuterCutoff (ag.cutoff o) (center o) s) := obs hy
      rw [nativeOuterCutoff_tsupport] at hz
      exact ⟨center o+(s:ℝ) • y,hz,eq⟩
    have active : z ∈ O := ⟨here,ag.observationBody_subset_source o seen⟩
    have tr (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ N) : ‖iteratedFDeriv ℝ j g z‖ ≤ T^j := by
      apply power o a (center o) (center a) s hs j hj hn z
      exact ⟨u.symm z,⟨seen,held raw⟩,(ag.chart a).right_inv here⟩
    have jet := buy b O {z} row opened (singleton_subset_iff.mpr active) sr
      (η.contDiff.comp_contDiffOn sr)
      (gate_inner_bound one b small c z g (sg.contDiffAt (opened.mem_nhds active)) tr)
      (fun x _ ↦ ⟨η.contDiff.contDiffAt,outer _⟩)
    have same : gate =ᶠ[𝓝 z] (η : CriticalEmbedding.E n → ℝ) ∘ row :=
      receiverGate_germ e u c b i active
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
    exact jet.budget.2.2 k hk z (mem_singleton _)
  · have zero := notMem_tsupport_iff_eventuallyEq.mp live
    rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
    change (b:ℝ)^k * ‖iteratedFDeriv ℝ k (fun _ : CriticalEmbedding.E n ↦ (0:ℝ)) z‖ ≤ C
    rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact hC

/-- Purchase a finite list of visits at their actual requested
orders. All subsequent clocks up to this same mesh use this price. -/
theorem MaterialPhaseCollar.exists_receiver_gate_price
    (depth : ℕ) (order : Fin (depth+1) → ℕ) :
    ∃ C : ℝ≥0, ∀ (center : idx → CriticalEmbedding.E n) (s : Pos), (s:ℝ) ≤ 1 →
      ∀ (o a : idx) (c : CriticalEmbedding.E n) (b : Pos), (b:ℝ) ≤ 1 →
      let e := ag.nativeCharts center s o
      let u := ag.nativeCharts center s a
      let W := closedBall c (materialGridRadius n b)
      W ⊆ ag.observationSet center s o → e.symm '' W ⊆ rim.body a →
      ∀ (i : Fin (depth+1)) (d : Pos), (d:ℝ) ≤ b →
        ForcingJet (order i) d univ univ (receiverGate e u c b i.val) C := by
  choose C paid using fun i : Fin (depth+1) ↦ rim.receiver_price i.val (order i)
  refine ⟨∑ i, C i,?_⟩
  intro center s hs o a c b small e u W obs held i d width
  have lower : (C i:ℝ) ≤ ((∑ j, C j : ℝ≥0):ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.single_le_sum (f:=C) (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  have fee := paid i center s hs o a c b small obs held
  refine ⟨fee.smooth,fee.budget.1,fee.budget.2.1.trans lower,?_⟩
  intro k hk z hz
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.2.le width k) (norm_nonneg _)).trans
    ((fee.budget.2.2 k hk z hz).trans lower)

#print axioms MaterialPhaseCollar.exists_receiver_gate_price

end CriticalEmbedding.Convergence
end
