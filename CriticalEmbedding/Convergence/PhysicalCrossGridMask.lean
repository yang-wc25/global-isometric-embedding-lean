import CriticalEmbedding.Convergence.PhysicalGridCutoffJets
import CriticalEmbedding.Convergence.PhysicalPacketTransitions

/-! A single prepaid scalar price for all grid masks seen from other
native charts, including cells only partially inside the solving chart. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped NNReal Classical ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Installation CriticalEmbedding.Endpoint
variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false

/-- Scaling the outer derivatives by d before composition avoids any
negative power of d in the transition price. Only the overlap is needed. -/
private theorem scalar_transition (e f : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) (hf : f ∈ maximalAtlas 𝓘(ℝ,X) ∞ M)
    (z : X) (hz : z ∈ f.target) (hit : f.symm z ∈ e.source)
    (mask : M → ℝ) (N : ℕ) (d : Pos) (small : (d:ℝ) ≤ 1)
    (T C : ℝ) (large : 1 ≤ T)
    (pr : ∀ k : ℕ, 1 ≤ k → k ≤ N+1 →
      ‖iteratedFDeriv ℝ k ((e : M → X) ∘ f.symm) z‖ ≤ T^k)
    (paid : ForcingJet N d e.target {e (f.symm z)} (mask ∘ (e.symm : X → M)) C)
    (k : ℕ) (hk : k ≤ N) :
    (d:ℝ)^k * ‖iteratedFDeriv ℝ k (mask ∘ (f.symm : X → M)) z‖ ≤
      ((N.factorial:ℝ) * T^N) * C := by
  let g := (e : M → X) ∘ (f.symm : X → M)
  let U := f.target ∩ (f.symm : X → M) ⁻¹' e.source
  have op : IsOpen U := f.isOpen_inter_preimage_symm e.open_source
  have here : z ∈ U := ⟨hz,hit⟩
  have maps : MapsTo g U e.target := fun _ hy ↦ e.map_source hy.2
  have eq : EqOn (mask ∘ (f.symm : X → M)) ((mask ∘ (e.symm : X → M)) ∘ g) U := by
    intro y hy
    simp only [comp_apply,g,e.left_inv hy.2]
  have pos : 0 < (d:ℝ)^k := pow_pos d.property _
  have outer (a : ℕ) (ha : a ≤ k) :
      ‖iteratedFDerivWithin ℝ a (mask ∘ (e.symm : X → M)) e.target (g z)‖ ≤ C / (d:ℝ)^k := by
    rw [iteratedFDerivWithin_of_isOpen a e.open_target (maps here)]
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one d.property.le small ha)
      (norm_nonneg _)).trans (paid.budget.2.2 a (ha.trans hk) _ (mem_singleton _))
  have compose := norm_iteratedFDerivWithin_comp_le (n := k) (s := U) (t := e.target)
    paid.smooth (maximalTransition_contDiffOn he hf) (by simp) e.open_target.uniqueDiffOn
    op.uniqueDiffOn maps here (C := C/(d:ℝ)^k) («D» := T) outer (fun p hp hp' ↦ by
      rw [iteratedFDerivWithin_of_isOpen p op here]
      exact pr p hp (by omega))
  have fac : (k.factorial:ℝ) ≤ (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_le hk
  have hT := zero_le_one.trans large
  rw [← iteratedFDerivWithin_of_isOpen k op here,eq.iteratedFDerivWithin (𝕜:=ℝ) k here]
  calc
    _ ≤ (d:ℝ)^k * ((k.factorial:ℝ) * (C/(d:ℝ)^k) * T^k) :=
      mul_le_mul_of_nonneg_left compose pos.le
    _ = ((k.factorial:ℝ) * T^k) * C := by field_simp [pos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul fac (pow_le_pow_right₀ large hk) (pow_nonneg hT _) (by positivity))
      paid.budget.2.1

/-- Prepaid before centres, native radius, grid mesh, solving width, lattice
translate, and both chart indices. If the lifted observer point is outside
the closed support, the whole mask germ is zero. Otherwise subordination
puts the point in the genuine open overlap, even on the support boundary. -/
theorem selected_cross_mask [CompactSpace M] [DecidableEq L]
    (A : BufferedScalarAtlas L n M) (N : ℕ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∀ c (s : Pos), (s:ℝ) ≤ 1 →
      ∀ o (b : Pos), (b:ℝ) ≤ 1 → ∀ d : Pos, (d:ℝ) ≤ b →
      ∀ (i j : L) (m : Fin n → ℤ) (Ω Z : Set X), Ω ⊆ (A.nativeCharts c s i).target →
      Z ⊆ Ω → Z ⊆ A.observationSet c s i →
      ForcingJet N d Ω Z (physicalGridMask A c s o b j m ∘
        ((A.nativeCharts c s i).symm : X → M)) μ := by
  obtain ⟨C,buy⟩ := exists_physicalGridMask_prices A N
  obtain ⟨T,hT,move⟩ := A.exists_packet_transition_price (fun j ↦ tsupport (A.part j))
    (fun j ↦ isClosed_tsupport _) (fun j ↦ A.subordinate j) N
  have feeNonneg : 0 ≤ ((N.factorial:ℝ)*T^N)*(C:ℝ) := by
    have := zero_le_one.trans hT
    positivity
  refine ⟨_,feeNonneg,?_⟩
  intro c s hs o b hb d hd i j m Ω Z target subset obs
  let f := A.nativeCharts c s i
  let e := A.nativeCharts c s j
  let mask := physicalGridMask A c s o b j m
  have hf : f ∈ maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have he : e ∈ maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart j) (c j) s
  have reg : ContDiffOn ℝ ∞ (mask ∘ (f.symm : X → M)) Ω :=
    ((physicalGridMask_smooth A c s o b j m).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hf)).contDiffOn.mono target
  refine ⟨reg,reg.of_le (by simp),feeNonneg,?_⟩
  intro k hk z hz
  have atTarget : z ∈ f.target := target (subset hz)
  by_cases live : f.symm z ∈ tsupport mask
  · have active := physicalGridMask_tsupport A c s o b j m live
    have src : f.symm z ∈ e.source := A.subordinate j active
    have seen : e (f.symm z) ∈ A.observationSet c s j :=
      (physicalGridSourceBody_spec A c s o b j m hs).2.1 ⟨_,live,rfl⟩
    have raw := buy c s hs o b hb d j m e.target {e (f.symm z)} e.open_target
      (Subset.rfl) (singleton_subset_iff.mpr (e.map_source src)) (singleton_subset_iff.mpr seen)
    rw [max_eq_left ((div_le_one b.property).mpr hd),one_pow,one_mul] at raw
    exact scalar_transition e f he hf z atTarget src mask N d (hd.trans hb) T C hT
      (move c s hs j i z (obs hz) active) raw k hk
  · have dead : (mask ∘ (f.symm : X → M)) =ᶠ[𝓝 z] (fun _ : X ↦ (0:ℝ)) :=
      (notMem_tsupport_iff_eventuallyEq.mp live).comp_tendsto (f.continuousAt_symm atTarget)
    change (d:ℝ)^k * ‖iteratedFDeriv ℝ k (mask ∘ (f.symm : X → M)) z‖ ≤ _
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => simpa using feeNonneg
    | succ k =>
      simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply,
        norm_zero,mul_zero] using feeNonneg
#print axioms selected_cross_mask
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
