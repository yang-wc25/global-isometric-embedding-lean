import CriticalEmbedding.Feedback.FreshBandRead

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance bandPrimaryFin (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

/-- The flattening used by PhysicalBand.total charges precisely one
square root of the real inter-band weight. The per-position norms may
vanish off support and no inactive position is charged a common maximum. -/
theorem broad_split_sum (family:Fin depth→PhysicalBand n M) (scales:Fin depth→ℝ)
    (v:∀ i, Fin (family i).count→ℝ) :
    (∑ a,Real.sqrt (mass family scales a)*v (read family a).1 (read family a).2)=
      ∑ i,Real.sqrt (scales i)*∑ t,v i t:=by
  let val:=fun p:Label family=>Real.sqrt (scales p.1)*v p.1 p.2
  change (∑ a,val (read family a))=_
  rw [(read family).sum_comp val]
  unfold Label
  rw [Fintype.sum_sigma]
  simp only [val,Finset.mul_sum]

/-- The cap can be paid at the same time as the first tariff. The
absolute sum of *root* multipliers, rather than energies, is at most two,
uniformly in the number of refinements. -/
theorem broad_layer_roots (r:ℕ) :
    ∃ cap:ℝ, 0<cap ∧ ∀ a:ℝ,0<a→a≤cap→
    let step:=a^(blockExponent r/4096)
    ∀ d:ℕ,(∑ t:Fin d,Real.sqrt (step^t.val)) ≤ 2 := by
  let ε:=blockExponent r/4096
  have ep:0<ε:=div_pos (blockExponent_pos r) (by norm_num)
  refine ⟨(1/4:ℝ)^ε⁻¹,by positivity,?_⟩
  intro a ap small step
  have sp:0<step:=Real.rpow_pos_of_pos ap _
  have quarter:step≤1/4:=by
    have hi:=Real.rpow_le_rpow ap.le small ep.le
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/4),inv_mul_cancel₀ ep.ne',Real.rpow_one] at hi
    exact hi
  have half:Real.sqrt step ≤ 1/2:=by
    nlinarith only [quarter,Real.sq_sqrt sp.le]
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Real.sqrt_one,Fin.val_succ,pow_succ,
      Real.sqrt_mul (pow_nonneg sp.le _),←Finset.sum_mul]
    exact (add_le_add (le_refl (1:ℝ)) (mul_le_mul ih half (Real.sqrt_nonneg step)
      (by norm_num : (0:ℝ)≤2))).trans_eq (by norm_num)

theorem broad_layer_bill {s:Fin depth→ℝ} (c:ℝ)
    (mass:(∑ i,Real.sqrt (s i))≤2) {B:ℝ} (bn:0≤B)
    (pay:Fin depth→ℝ) (layer:∀i,c*pay i≤B/2) :
    c*(∑ i,Real.sqrt (s i)*pay i) ≤ B:=by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, Real.sqrt (s i)*(B/2) := by
      refine Finset.sum_le_sum (fun i _=>?_ )
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (layer i) (Real.sqrt_nonneg _)
    _ = (∑ i,Real.sqrt (s i))*(B/2) := (Finset.sum_mul ..).symm
    _ ≤ 2*(B/2) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ = B := by ring

/-- The source prices refer to the retained physical bands before the
extra layer multipliers, and already include each column's own atom mass.
No spectral or mean price replaces a first-variation bound. -/
def broad_primary_costs (family:Fin depth → PhysicalBand n M)
    (scales:Fin depth→ℝ) (positive:∀ i,0≤scales i)
    (site:Site₀) (m d:ℕ)
    (pay:∀ i,idx→X₀→Fin (family i).count→ℝ)
    (strain:∀ i,idx→X₀→ℕ→Fin (family i).count→ℝ)
    (osc:∀ i,∀ t,(family i).wavelength t ≠ 0)
    (jets:∀ i b z,z∈site.obs b → ∀ t,
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
        ((family i).primary.realPosition t) (pay i b z t) ∧
      NativePacketBound (site.chart b) z (quarticFeedbackOrder m d) site.δ
        ((family i).primary.imagPosition t) (pay i b z t))
    (first:∀ i b z,z∈site.obs b → ∀ t k,k≤m→∀ u v:X₀,
      Nonempty (QuarticComponentJet (fun y => quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=𝓘(ℝ,X₀)) site.σ site.reference ((family i).primary.realPosition t)) y)
        z k site.δ (strain i b z k t*(‖u‖*‖v‖))))
    (roots:(∑ i,Real.sqrt (scales i))≤2)
    (motion:∀ i b z,z∈site.obs b →
      |Real.sqrt site.amplitude| *(∑ t,pay i b z t) ≤
        site.amplitude^(1/2-1/40:ℝ)/2)
    (compare:∀ i b z,z∈site.obs b → ∀ k≤m,
      |Real.sqrt site.amplitude| *(∑ t,strain i b z k t) ≤
        site.amplitude^(2+1/8:ℝ)/2) :
    SampledPrimaryCosts (fixedLabelCells (Fintype.card (Label family)))
      (primaryAtomicLaw (mass family scales)) id (raw family) (wave family)
        site m d 1 1 where
  value b z a := Real.sqrt (mass family scales a)*pay (read family a).1 b z (read family a).2
  error b z k a := Real.sqrt (mass family scales a)*strain (read family a).1 b z k (read family a).2
  wave_ne a:=osc (read family a).1 (read family a).2
  native:=by
    intro b z hz a
    rw [positions family scales positive]
    have he:=nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have hit:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
    obtain ⟨re,im⟩:=jets (read family a).1 b z hz (read family a).2
    exact ⟨nativePacketBound_nonnegative_smul ((raw family).realSmooth a) he hit
      (Real.sqrt_nonneg (mass family scales a)) re,
      nativePacketBound_nonnegative_smul ((raw family).imagSmooth a) he hit
      (Real.sqrt_nonneg (mass family scales a)) im⟩
  homogeneous:=by
    intro b z hz a k hk u v
    rw [positions family scales positive]
    let ρ:=Real.sqrt (mass family scales a)
    let f:=fun y=>quarticPacketComponent (site.chart b) u v
      (linearStrain (I:=𝓘(ℝ,X₀)) site.σ site.reference ((raw family).realPosition a)) y
    have same:(fun y=>quarticPacketComponent (site.chart b) u v
        (linearStrain (I:=𝓘(ℝ,X₀)) site.σ site.reference
          (((raw family).reweight (mass family scales)).realPosition a)) y)= ρ • f :=
      funext fun y=>primary_strain_smul site.reference _ ((raw family).realSmooth a)
        site.σ ρ (site.chart b) u v y
    rw [same,mul_assoc]
    exact primary_jet_nonnegative_smul (Real.sqrt_nonneg (mass family scales a))
      (first (read family a).1 b z hz (read family a).2 k hk u v).some
  movement:=by
    intro b z hz
    rw [pow_one]
    change |Real.sqrt site.amplitude| * (∑ a : Fin (Fintype.card (Label family)),
      Real.sqrt (mass family scales a)*pay (read family a).1 b z (read family a).2) ≤ _
    rw [broad_split_sum family scales (fun i=>pay i b z)]
    simpa only [zero_add,one_mul,mul_zero,zero_div,Real.rpow_zero,mul_one] using
      broad_layer_bill (s:=scales) |Real.sqrt site.amplitude| roots
        (Real.rpow_nonneg site.positive.le (1/2-1/40)) (fun i=>∑ t,pay i b z t) (fun i=>motion i b z hz)
  comparison:=by
    intro b z hz k hk
    rw [pow_one,one_mul]
    change |Real.sqrt site.amplitude| * (∑ a : Fin (Fintype.card (Label family)),
      Real.sqrt (mass family scales a)*strain (read family a).1 b z k (read family a).2) ≤ _
    rw [broad_split_sum family scales (fun i=>strain i b z k)]
    exact broad_layer_bill (s:=scales) |Real.sqrt site.amplitude| roots
      (Real.rpow_nonneg site.positive.le _) (fun i=>∑ t,strain i b z k t) (fun i=>compare i b z hz k hk)

#print axioms broad_layer_roots
#print axioms broad_layer_bill
#print axioms broad_split_sum
#print axioms broad_primary_costs
end CriticalEmbedding.Feedback.PhysicalBand
end
