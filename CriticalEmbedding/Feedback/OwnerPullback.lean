import CriticalEmbedding.Feedback.PhysicalRevisits

/-! A carrier is affine only in its own chart. Pull the measured tensor
back with both transition differentials. No phase or supporting plane
is chosen in the observing chart. -/

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "IM" => 𝓘(ℝ,X)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000


namespace PhysicalBand
variable {m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
local notation "Site" => MixedPhysicalSite Key idx n M


local notation "Tensor" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096


variable [T2Space M] [CompactSpace M]
local notation "Raw" => TensorSection (I:=IM) (M:=M)

theorem owner_tensor_price (site : Site) (owner a : idx) (T : Raw) {N : ℕ} {d : Pos}
    (unit : (d:ℝ) ≤ 1) (z : X) (hz : z ∈ site.obs a)
    (live : (site.chart a).symm z ∈ site.window owner)
    {P : ℝ} (input : ForcingJet N d (site.chart owner).target
      {(site.chart owner) ((site.chart a).symm z)} (chartTensorField (site.chart owner) T) P) :
    ∀ k ≤ N, (d:ℝ)^k * ‖iteratedFDeriv ℝ k (chartTensorField (site.chart a) T) z‖ ≤
      forcingTransitionPrice (site.transition N) N * P := by
  let e := site.chart owner
  let ob := site.chart a
  let R := (e : M → X) ∘ (ob.symm : X → M)
  let O := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have opened : IsOpen O := ob.isOpen_inter_preimage_symm e.open_source
  have chart : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have member : z ∈ O := ⟨chart,site.inside owner live⟩
  have map : MapsTo R O e.target := fun _ ht => e.map_source ht.2
  have reg : ContDiffOn ℝ ∞ R O := maximalTransition_contDiffOn (maximal owner) (maximal a)
  obtain ⟨one,estimate⟩ := site.atlas.integerPacketTransitionCost_spec site.window
    site.closed site.inside N
  have pay : ∀ y ∈ ({z} : Set X), ∀ k : ℕ, 1 ≤ k → k ≤ N+1 →
      ‖iteratedFDeriv ℝ k R y‖ ≤ (site.transition N)^k := by
    intro y hy k lo hi
    rw [mem_singleton_iff.mp hy]
    exact estimate site.center site.scale site.smallScale owner a z hz live k lo (by omega)
  have data : ForcingJet N d e.target (R '' {z}) (chartTensorField e T) P := by
    rw [Set.image_singleton]
    exact input
  have result := ForcingJet.pullback e.open_target opened (singleton_subset_iff.mpr member)
    R reg map unit (site.transition N) (zero_le_one.trans one) pay data
  have eq : chartTensorField ob T =ᶠ[𝓝 z] fun y =>
      (chartTensorField e T (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y) := by
    filter_upwards [opened.mem_nhds member] with y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro w
    exact quarticPacketComponent_chart_transition e ob (maximal owner) (maximal a)
      T y u w hy.1 hy.2
  intro k hk
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact result.budget.2.2 k hk z (mem_singleton _)

#print axioms owner_tensor_price

theorem transport_price_nn (site : Site) (N : ℕ) :
    0 ≤ forcingTransitionPrice (site.transition N) N := by
  have ht : 1 ≤ site.transition N :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  unfold forcingTransitionPrice
  apply Finset.sum_nonneg
  intro j _
  have p : 0 ≤ site.transition N := zero_le_one.trans ht
  unfold packetTransportPrice
  positivity

private theorem price_smul_slot {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → V} {k : ℕ} {x : X} (c : ℝ) (reg : ContDiffAt ℝ k f x) :
    ‖iteratedFDeriv ℝ k (fun y => c • f y) x‖ = |c| * ‖iteratedFDeriv ℝ k f x‖ := by
  rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs]

/-- Only labels whose physical supports meet the observation are
charged. Every derivative of the other summands vanishes there. -/
theorem observer_sum {I : Type*} [Fintype I]
    (site : Site) (owner : I → idx) (T : I → Raw) (support : I → Set M)
    (inside : ∀ i, support i ⊆ site.window (owner i))
    (mass : I → ℝ) {N : ℕ} {d : Pos} (unit : (d:ℝ) ≤ 1)
    {P C : ℝ} (np : 0 ≤ P) (nc : 0 ≤ C)
    (smooth : ∀ i a, ContDiffOn ℝ ∞ (chartTensorField (site.chart a) (T i)) (site.chart a).target)
    (off : ∀ i a z, z ∈ (site.chart a).target → (site.chart a).symm z ∉ support i →
      chartTensorField (site.chart a) (T i) =ᶠ[𝓝 z] fun _ => 0)
    (bought : ∀ i, let e := site.chart (owner i)
      ForcingJet N d e.target (e '' support i) (chartTensorField e (T i)) P)
    (occupancy : ∀ x, (∑ i : I with x ∈ support i, |mass i|) ≤ C)
    (a : idx) :
    ForcingJet N d (site.chart a).target (site.obs a)
      (fun z => ∑ i, mass i • chartTensorField (site.chart a) (T i) z)
      (C * (forcingTransitionPrice (site.transition N) N * P)) := by
  let e := site.chart a
  let live := fun i => chartTensorField e (T i)
  let price := forcingTransitionPrice (site.transition N) N * P
  have nn : 0 ≤ price := mul_nonneg (transport_price_nn site _) np
  have paid (i : I) : ContDiffOn ℝ ∞ (fun z => mass i • live i z) e.target :=
    (smooth i a).const_smul _
  have reg : ContDiffOn ℝ ∞ (fun z => ∑ i, mass i • live i z) e.target :=
    ContDiffOn.sum (fun i _ => paid i)
  refine ⟨reg,reg.of_le (by simp),mul_nonneg nc nn,?_⟩
  intro k hk z hz
  have chart : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have nearZ := e.open_target.mem_nhds chart
  have differentiable (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      ContDiffAt ℝ k (fun z => mass i • live i z) z :=
    ((paid i).contDiffAt nearZ).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply differentiable]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg d.property.le _)).trans
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (occupancy (e.symm z)) nn)
  rw [Finset.sum_mul,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  have regular : ContDiffAt ℝ k (live i) z := ((smooth i a).contDiffAt nearZ).of_le (by simp)
  rw [price_smul_slot (mass i) regular,mul_left_comm]
  split
  · rename_i hi
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have source := bought i
    apply owner_tensor_price site (owner i) a (T i) unit z hz (inside i hi) _ k hk
    refine ⟨source.smooth,source.budget.1,source.budget.2.1,?_⟩
    intro j hj p hit
    rw [mem_singleton_iff.mp hit]
    exact source.budget.2.2 _ hj _ ⟨e.symm z,hi,rfl⟩
  · rename_i inactive
    have vanish : live i =ᶠ[𝓝 z] (fun _ => 0) := off i a z chart inactive
    rw [(vanish.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,iteratedFDeriv_fun_zero,
      Pi.zero_apply,norm_zero,mul_zero,mul_zero]

#print axioms observer_sum
#print axioms transport_price_nn

end PhysicalBand
end CriticalEmbedding.Feedback
