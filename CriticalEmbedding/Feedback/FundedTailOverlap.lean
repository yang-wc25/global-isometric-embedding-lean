import CriticalEmbedding.Feedback.FundedTailPurchase
import CriticalEmbedding.Feedback.FundedMetricPull

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedTailOverlap
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedTailOverlapFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedTailOverlapFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

open GlobalEmbedding.Continuation
local notation "MetricG" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

local notation "Pos" => {x : ℝ // 0 < x}

def fundedTailChain (T : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), (k.factorial:ℝ)*T^k

/-- Pull an arbitrary operator field to a single observation. Only
positive derivatives of the transition are needed, in either chart. -/
theorem ForcingJet.funded_tail_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ} {v : Pos} (hv : (v:ℝ) ≤ 1) {U O Z : Set X} {z : X}
    (openU : IsOpen U) (openO : IsOpen O) (center : z ∈ U) (R : X → X)
    (reg : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U O) (sample : R z ∈ Z)
    (T : ℝ) (one : 1 ≤ T) (tr : ∀ k, 1 ≤ k → k ≤ N+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k)
    {f : X → W} {C : ℝ} (src : ForcingJet N v O Z f C) :
    ForcingJet N v U {z} (f ∘ R) (fundedTailChain T N*C) := by
  let A := ∑ k ∈ Finset.range (N+1), (k.factorial:ℝ)*T^k
  have a0 : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans one) _)
  have comp : ForcingJet N v U {z} (f ∘ R) (A*C) := by
    have smooth := src.smooth.comp reg maps
    refine ⟨smooth,smooth.of_le (by simp),mul_nonneg a0 src.budget.2.1,?_⟩
    intro k hk y hy
    have yz : y = z := Set.mem_singleton_iff.mp hy
    subst y
    let B := C/(v:ℝ)^k
    have pos := pow_pos v.property k
    have outer (p : ℕ) (hp : p ≤ k) : ‖iteratedFDerivWithin ℝ p f O (R z)‖ ≤ B := by
      rw [iteratedFDerivWithin_of_isOpen p openO (maps center)]
      apply (le_div_iff₀ pos).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le hv hp) (norm_nonneg _)).trans
        (src.budget.2.2 p (hp.trans hk) _ sample)
    have bound := norm_iteratedFDerivWithin_comp_le src.smooth reg (n := k) (by simp) openO.uniqueDiffOn
      openU.uniqueDiffOn maps center (C := B) («D» := T) outer (fun p h1 hp ↦ by
        rw [iteratedFDerivWithin_of_isOpen p openU center]
        exact tr p h1 (by omega))
    have price : (k.factorial:ℝ)*T^k ≤ A := Finset.single_le_sum
      (f := fun p : ℕ ↦ (p.factorial:ℝ)*T^p)
      (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans one) p)) (Finset.mem_range.mpr (by omega))
    calc
      _ = (v:ℝ)^k*‖iteratedFDerivWithin ℝ k (f ∘ R) U z‖ := by rw [iteratedFDerivWithin_of_isOpen k openU center]
      _ ≤ (v:ℝ)^k*((k.factorial:ℝ)*B*T^k) := mul_le_mul_of_nonneg_left bound pos.le
      _ = ((k.factorial:ℝ)*T^k)*C := by
        dsimp only [B]
        field_simp [pos.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right price src.budget.2.1

  exact comp

private theorem funded_tail_flip_comp {U₁ U₂ U₃ : Type*}
    [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
    [NormedAddCommGroup U₃] [NormedSpace ℝ U₃] :
    ‖(ContinuousLinearMap.compL ℝ U₁ U₂ U₃).flip‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le w v

theorem ForcingJet.funded_tail_slots {N : ℕ} {b : Pos} {U Z : Set X}
    (op : IsOpen U) (inside : Z ⊆ U) {R : X → X →L[ℝ] X} {K : ℝ}
    (jet : ForcingJet N b U Z R K) :
    ForcingJet N b U Z (fun x ↦ fundedMetricPullSlots (R x)) ((2:ℝ)^N*K*K) := by
  let L := (ContinuousLinearMap.compL ℝ X X ℝ).flip
  let H := ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X)
  let J := (ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip
  have first := (ForcingJet.linear op inside L jet).increase
    (mul_le_of_le_one_left jet.budget.2.1 (funded_tail_flip_comp (U₁:=X) (U₂:=X) (U₃:=ℝ)))
  have second := (ForcingJet.linear op inside H first).increase
    (mul_le_of_le_one_left jet.budget.2.1 (ContinuousLinearMap.norm_compL_le _ _ _ _))
  have third := (ForcingJet.linear op inside J jet).increase
    (mul_le_of_le_one_left jet.budget.2.1
      (funded_tail_flip_comp (U₁:=X) (U₂:=X) (U₃:=StrongDual ℝ X)))
  exact ForcingJet.bilinear op inside (ContinuousLinearMap.compL ℝ Form Form Form)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) second third

def fundedTailTransition (ag : BufferedScalarAtlas idx n M) (Q : ℕ) : ℝ :=
  ag.integerPacketTransitionCost ag.observationBody
    (fun i ↦ (ag.compact_observationBody i).isClosed) ag.observationBody_subset_source Q

def fundedTailPullPrice (ag : BufferedScalarAtlas idx n M) (Q : ℕ) (K : ℝ) : ℝ :=
  let T := fundedTailTransition ag Q
  let A := fundedTailChain T Q
  let C := A*T^(Q+1)
  (2:ℝ)^Q*(A*K)*((2:ℝ)^Q*C*C)

variable (site : Site) (g : MetricG)

/-- An observed operator transports two covariant slots by the inverse
transition. Its estimate uses only the room jet on its actual support. -/
theorem fundedMetricOwnerPull_tail (a i : idx)
    (N : NormalMeanChart S q site.reference (site.chart i) site.σ)
    {Q : ℕ} {b : Pos} (hb : (b:ℝ) ≤ 1) {K : ℝ}
    {Ω : Set X} (opened : IsOpen Ω) (covers : N.support ⊆ Ω)
    (jet : ForcingJet Q b Ω N.support (fundedMetricOne site g i N) K)
    (z : X) (hz : z ∈ site.obs a)
    (live : (site.chart a).symm z ∈ (site.chart i).source)
    (hit : site.chart i ((site.chart a).symm z) ∈ N.support)
    (observed : site.chart i ((site.chart a).symm z) ∈ site.obs i) :
    ∃ chartU : Set X, IsOpen chartU ∧ z ∈ chartU ∧
      ForcingJet Q b chartU {z} (fundedMetricOwnerPull site g a i N)
        (fundedTailPullPrice site.atlas Q K) := by
  let d := site.chart a
  let e := site.chart i
  let R := (e : M → X) ∘ (d.symm : X → M)
  let x := d.symm z
  let p := R z
  let W := (d : M → X) ∘ (e.symm : X → M)
  let U := d.target ∩ (d.symm : X → M) ⁻¹' e.source
  let O := e.target ∩ (e.symm : X → M) ⁻¹' d.source
  have target : z ∈ d.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have back : e.symm p = x := e.left_inv live
  have atU : z ∈ U := ⟨target,live⟩
  have atO : p ∈ O := by
    refine ⟨e.map_source live,?_⟩
    change e.symm p ∈ d.source
    rw [back]
    exact d.map_target target
  have maximal (k : idx) : site.chart k ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart k) (site.center k) site.scale
  have op : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have oq : IsOpen O := e.isOpen_inter_preimage_symm d.open_source
  have sr : ContDiffOn ℝ ∞ R U := maximalTransition_contDiffOn (maximal i) (maximal a)
  have sw : ContDiffOn ℝ ∞ W O := maximalTransition_contDiffOn (maximal a) (maximal i)
  let ag := site.atlas
  have tr := ag.integerPacketTransitionCost_spec ag.observationBody
    (fun j ↦ (ag.compact_observationBody j).isClosed) ag.observationBody_subset_source Q
  have inI : x ∈ ag.observationBody i := by
    refine ⟨site.center i + (site.scale:ℝ) • p,?_,back⟩
    change p ∈ tsupport (nativeOuterCutoff (ag.cutoff i) (site.center i) site.scale) at observed
    rwa [nativeOuterCutoff_tsupport] at observed
  have inA : e.symm p ∈ ag.observationBody a := by
    rw [back]
    refine ⟨site.center a + (site.scale:ℝ) • z,?_,rfl⟩
    change z ∈ tsupport (nativeOuterCutoff (ag.cutoff a) (site.center a) site.scale) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  let T := fundedTailTransition ag Q
  have hT : 1 ≤ T := tr.1
  have forward : ∀ k, 1 ≤ k → k ≤ Q+1 → ‖iteratedFDeriv ℝ k R z‖ ≤ T^k :=
    fun k hk kn ↦ tr.2 site.center site.scale site.smallScale i a z hz inI k hk (by omega)
  have backward : ∀ k, 1 ≤ k → k ≤ Q+1 → ‖iteratedFDeriv ℝ k W p‖ ≤ T^k :=
    fun k hk kn ↦ tr.2 site.center site.scale site.smallScale a i p observed inA k hk (by omega)
  have neighborhood : U ∩ R ⁻¹' (O ∩ Ω) ∈ 𝓝 z :=
    inter_mem (op.mem_nhds atU)
      ((sr.continuousOn.continuousAt (op.mem_nhds atU)).preimage_mem_nhds
        ((oq.inter opened).mem_nhds (show R z ∈ O ∩ Ω from ⟨atO,covers hit⟩)))
  obtain ⟨H,subH,oh,zh⟩ := _root_.mem_nhds_iff.mp neighborhood
  have one : ({z} : Set X) ⊆ H := Set.singleton_subset_iff.2 zh
  have restr := sr.mono (show H ⊆ U from fun _ h ↦ (subH h).1)
  have toO : MapsTo R H O := fun _ h ↦ (subH h).2.1
  have toΩ : MapsTo R H Ω := fun _ h ↦ (subH h).2.2
  have jac : ForcingJet Q b O {p} (fderiv ℝ W) (T^(Q+1)) := by
    apply ForcingJet.derivative oq sw (pow_nonneg (zero_le_one.trans hT) _)
    intro k hk y hy
    have yp : y = p := Set.mem_singleton_iff.mp hy
    subst y
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ b.2.le hb)).trans
      ((backward _ (by omega) (by omega)).trans (pow_le_pow_right₀ hT (by omega)))
  have onRoom := ForcingJet.funded_tail_comp hb oh opened zh R restr toΩ hit T hT forward jet
  have inverse := ForcingJet.funded_tail_comp hb oh oq zh R restr toO
    (show R z ∈ ({p} : Set X) from Set.mem_singleton p) T hT forward jac
  have both := ForcingJet.funded_tail_slots oh one inverse
  refine ⟨H,oh,zh,?_⟩
  exact ForcingJet.bilinear oh one (ContinuousLinearMap.compL ℝ Form Form Y)
    (ContinuousLinearMap.norm_compL_le _ _ _ _) onRoom both

#print axioms ForcingJet.funded_tail_comp
#print axioms ForcingJet.funded_tail_slots
#print axioms fundedMetricOwnerPull_tail

end FundedTailOverlap
end CriticalEmbedding.Convergence
end
