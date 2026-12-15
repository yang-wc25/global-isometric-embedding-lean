import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary

/-! The compact observer difference after local cancellation of the uncut
receiver. The actual installed positions move between the two charts;
no Gaussian with aperture zero is assigned a compact support. -/
noncomputable section
open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence Convergence.Smoothing Endpoint Installation Correction.Phase1 CriticalEmbedding.Phase1

set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mtFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance mtFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Chart" => OpenPartialHomeomorph M X
local notation "Model₁" => 𝓘(ℝ,X)
local notation "Demand" => TensorSection (I := Model₁) (M := M)

namespace FreshRadialWindow

private theorem slots_to_true_field (n : ℕ) :
    ∃ B ≥ (0:ℝ), ∀ {N : ℕ} {w : Pos} {Ω : Set (E n)} {x : E n} {S₀ : ℝ}
      (G : E n → ChartForm (E n)), IsOpen Ω → x ∈ Ω →
      let unit := EuclideanSpace.basisFun (Fin n) ℝ
      (∀ a b, ForcingJet N w Ω {x} (fun z => G z (unit a) (unit b)) S₀) →
      ForcingJet N w Ω {x} G (B*S₀) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let coord := fun i => (b.coord i).toContinuousLinearMap
  let f := fun p : Fin n × Fin n => (coord p.1).smulRight (coord p.2)
  let B := fun p => (ContinuousLinearMap.id ℝ ℝ).smulRight (f p)
  refine ⟨∑ p, ‖B p‖,Finset.sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  intro N w Ω x S₀ G opened hx unit given
  have sub := singleton_subset_iff.mpr hx
  let read := fun (p : Fin n × Fin n) (z : E n) => G z (b p.1) (b p.2)
  have owned (p : Fin n × Fin n) : ForcingJet N w Ω {x} (read p) S₀ := given p.1 p.2
  have total := ForcingJet.sum opened sub Finset.univ
    (fun p z => B p (read p z)) (fun p => ‖B p‖*S₀)
    (fun p _ => ForcingJet.linear opened sub (B p) (owned p))
  rw [Finset.sum_mul]
  refine ForcingJet.congr opened sub total ?_
  intro z _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change G z u v = (∑ p : Fin n × Fin n, B p (read p z)) u v
  calc
    _ = G z (∑ i, b.repr u i • b i) (∑ j, b.repr v j • b j) := by rw [b.sum_repr,b.sum_repr]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [map_sum,map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
        smul_eq_mul,Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change b.repr v j * (b.repr u i * G z (b i) (b j)) =
        G z (b i) (b j) * (b.repr u i * b.repr v j)
      ring

variable {I : Type*} [Fintype I] {J : I → Type*} [∀ t, Fintype (J t)]

/-- The local error to be pulled back uses the assembled compact tensor,
not the full-space intermediate receiver column. -/
def measuredCompactError (V : ∀ t, GlobalSamplingPrimary (J t) n M) (H : Demand)
    (gain : ℝ) (e : Chart) (z : X) : ChartForm X :=
  gain • ((∑ t, ∑ j, (V t).chartMean e j z) - chartTensorField e H z)

private theorem packet_velocity_off (e : Chart) (he : e ∈ maximalAtlas Model₁ ∞ M)
    (F : M → Y) (reg : ContMDiff Model₁ 𝓘(ℝ,Y) ∞ F)
    (z : X) (hz : z ∈ e.target) (off : e.symm z ∉ tsupport F) (u : X) :
    weightChartVelocity e F z u = 0 := by
  have gone : F ∘ (e.symm : X → M) =ᶠ[𝓝 z] (0 : X → Y) :=
    (notMem_tsupport_iff_eventuallyEq.mp off).comp_tendsto (e.continuousAt_symm hz)
  refine (fderiv_chart_repr_apply F e he hz (reg.contMDiffAt.mdifferentiableAt (by simp)) u).symm.trans ?_
  rw [gone.fderiv_eq (𝕜:=ℝ)]
  simp

/-- Boundary-safe disappearance of *all* observed derivatives off the
actual closed body. No derivative is inferred from a pointwise zero. -/
theorem measured_compact_off (V : ∀ t, GlobalSamplingPrimary (J t) n M) (H : Demand)
    (gain : ℝ) (f : Chart) (hf : f ∈ maximalAtlas Model₁ ∞ M)
    (K : Set M) (closed : IsClosed K)
    (supp : ∀ t j, tsupport ((V t).realPosition j) ⊆ K ∧ tsupport ((V t).imagPosition j) ⊆ K)
    (tight : ∀ p ∉ K, H p = 0)
    (z : X) (hz : z ∈ f.target) (inactive : f.symm z ∉ K) :
    measuredCompactError V H gain f =ᶠ[𝓝 z] 0 := by
  have outside := (f.continuousAt_symm hz).eventually (closed.isOpen_compl.eventually_mem inactive)
  filter_upwards [outside,f.open_target.mem_nhds hz] with x hx h₁
  have off : f.symm x ∉ K := hx
  have gone (t : I) (j : J t) : (V t).chartMean f j x = 0 := by
    have realGone := packet_velocity_off f hf _ ((V t).realSmooth j)
      x h₁ (fun h => off ((supp t j).1 h))
    have imagGone := packet_velocity_off f hf _ ((V t).imagSmooth j)
      x h₁ (fun h => off ((supp t j).2 h))
    ext u v
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity f ((V t).realPosition j) x u)
      (weightChartVelocity f ((V t).realPosition j) x v) +
        inner ℝ (weightChartVelocity f ((V t).imagPosition j) x u)
          (weightChartVelocity f ((V t).imagPosition j) x v)) = 0
    simp only [realGone,imagGone,inner_zero_right,add_zero,mul_zero]
  have target : chartTensorField f H x = 0 := by
    ext u v
    change H (f.symm x) (inverseChartTangent f x u) (inverseChartTangent f x v) = 0
    rw [tight _ off]
    rfl
  simp [measuredCompactError,gone,target]
#print axioms measured_compact_off

private theorem compact_transition (V : ∀ t, GlobalSamplingPrimary (J t) n M)
    (H : Demand) (gain : ℝ)
    (e f : Chart) (he : e ∈ maximalAtlas Model₁ ∞ M) (hf : f ∈ maximalAtlas Model₁ ∞ M)
    (z u v : X) (hz : z ∈ f.target) (live : f.symm z ∈ e.source) :
    let π₀ := (e : M → X) ∘ (f.symm : X → M)
    measuredCompactError V H gain f z u v =
      measuredCompactError V H gain e (π₀ z) (fderiv ℝ π₀ z u) (fderiv ℝ π₀ z v) := by
  intro π₀
  have slot (t) (j) : (V t).chartMean f j z u v =
      (V t).chartMean e j (π₀ z) (fderiv ℝ π₀ z u) (fderiv ℝ π₀ z v) :=
    quarticPacketComponent_chart_transition e f he hf
      (physicalHermitianMeanTensor ((V t).realPosition j) ((V t).imagPosition j)).val z u v hz live
  have target : chartTensorField f H z u v =
      chartTensorField e H (π₀ z) (fderiv ℝ π₀ z u) (fderiv ℝ π₀ z v) :=
    quarticPacketComponent_chart_transition e f he hf H z u v hz live
  simp only [measuredCompactError,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply,slot,target]

private theorem active_chart (e f : Chart)
    (he : e ∈ maximalAtlas Model₁ ∞ M) (hf : f ∈ maximalAtlas Model₁ ∞ M)
    {Ω : Set X} (op : IsOpen Ω) :
    let π₀ := (e : M → X) ∘ (f.symm : X → M)
    let U := (f.target ∩ (f.symm : X → M) ⁻¹' e.source) ∩ π₀ ⁻¹' Ω
    IsOpen U ∧ ContDiffOn ℝ ∞ π₀ U ∧ MapsTo π₀ U Ω := by
  intro π₀ U
  have all := maximalTransition_contDiffOn he hf
  have o := f.isOpen_inter_preimage_symm e.open_source
  exact ⟨all.continuousOn.isOpen_inter_preimage o op,all.mono inter_subset_left,fun _ hz => hz.2⟩

/-- A matrix of owner fees for the *combined* compact discrepancy buys
the same discrepancy at every observer.  The two derivatives of the
transition are taken in both slots and at the true common point. -/
theorem measured_compact_observer {L : Type*} [Fintype L] [CompactSpace M]
    (A : BufferedScalarAtlas L n M) (body : L → Set M)
    (closed : ∀ i, IsClosed (body i)) (inside : ∀ i, body i ⊆ (A.chart i).source) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ c (s : Pos), (s:ℝ) ≤ 1 → ∀ i j (w : Pos), (w:ℝ) ≤ 1 →
    ∀ (K : Set M), IsClosed K → K ⊆ body i →
      ∀ {P : Type*} [Fintype P] {J₀ : P → Type*} [∀ t, Fintype (J₀ t)]
        (V : ∀ t, GlobalSamplingPrimary (J₀ t) n M)
        (H : Demand) (gain : ℝ) (Ω : Set X) (fee : ℝ), IsOpen Ω → 0 ≤ fee →
      (∀ t b, tsupport ((V t).realPosition b) ⊆ K ∧ tsupport ((V t).imagPosition b) ⊆ K) →
      (∀ p ∉ K, H p = 0) →
      let e := A.nativeCharts c s i
      let f := A.nativeCharts c s j
      let unit := EuclideanSpace.basisFun (Fin n) ℝ
      (∀ p ∈ K, e p ∈ Ω ∧
        ∀ a b, ForcingJet m w Ω {e p} (fun y =>
          measuredCompactError V H gain e y (unit a) (unit b)) fee) →
      ∀ z ∈ A.observationSet c s j, ∀ u v : X,
        ForcingJet m w f.target {z} (fun y => measuredCompactError V H gain f y u v)
          (C*fee*(‖u‖*‖v‖)) := by
  obtain ⟨B,hB,assemble⟩ := slots_to_true_field n
  obtain ⟨T,hT,changeCharts⟩ := A.exists_packet_transition_price body closed inside m
  let top := ∑ k ∈ Finset.range (m+1), |packetTransportPrice T k|
  have pos : 0 ≤ top := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨top*B,mul_nonneg pos hB,?_⟩
  intro c s hs i j w hw K tight inclusion P _ J₀ _ V H gain Ω fee op fp supp out e f unit
    paid z hz u v
  have he : e ∈ maximalAtlas Model₁ ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s
  have hf : f ∈ maximalAtlas Model₁ ∞ M :=
    nativeChart_mem_maximalAtlas (A.smoothChart j) (c j) s
  have hz₀ : z ∈ f.target := nativeOuterCutoff_support_in_chart (A.supportCutoff j) _ _ hz
  let π₀ := (e : M → X) ∘ (f.symm : X → M)
  let U := (f.target ∩ (f.symm : X → M) ⁻¹' e.source) ∩ π₀ ⁻¹' Ω
  let G := measuredCompactError V H gain e
  let F₀ := fun y => measuredCompactError V H gain f y u v
  let pull := fun y => G (π₀ y) (fderiv ℝ π₀ y u) (fderiv ℝ π₀ y v)
  obtain ⟨opened,sm,maps⟩ := active_chart e f he hf op
  have actual (y : X) (hy : y ∈ f.target) (active : f.symm y ∈ K) :
      y ∈ U ∧ ForcingJet m w Ω {π₀ y} G (B*fee) := by
    obtain ⟨hit,price⟩ := paid _ active
    exact ⟨⟨⟨hy,inside i (inclusion active)⟩,hit⟩,assemble G op hit price⟩
  have near₀ (y : X) (hy : y ∈ U) : F₀ =ᶠ[𝓝 y] pull := by
    filter_upwards [opened.mem_nhds hy] with t ht
    exact compact_transition V H gain e f he hf t u v ht.1.1 ht.1.2
  have dead (y : X) (hy : y ∈ f.target) (absent : f.symm y ∉ K) : F₀ =ᶠ[𝓝 y] (0 : X → ℝ) := by
    filter_upwards [measured_compact_off V H gain f hf K tight supp out y hy absent] with t ht
    exact congrArg (fun B₀ : ChartForm X => B₀ u v) ht
  have smooth : ContDiffOn ℝ ∞ F₀ f.target := by
    intro y hy
    by_cases active : f.symm y ∈ K
    · obtain ⟨live,paid₀⟩ := actual y hy active
      have regJ := sm.fderiv_of_isOpen opened (m:=∞) (by simp)
      have reg : ContDiffOn ℝ ∞ pull U :=
        ((paid₀.smooth.comp sm maps).clm_apply (regJ.clm_apply contDiffOn_const)).clm_apply
          (regJ.clm_apply contDiffOn_const)
      exact ((reg.contDiffAt (opened.mem_nhds live)).congr_of_eventuallyEq
        (near₀ y live)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (dead y hy active)).contDiffWithinAt
  have nonneg : 0 ≤ top*B*fee*(‖u‖*‖v‖) := by positivity
  refine ⟨smooth,smooth.of_le (by simp),nonneg,?_⟩
  intro k hk y hy
  rw [mem_singleton_iff] at hy
  subst y
  change (w:ℝ)^k * ‖iteratedFDeriv ℝ k F₀ z‖ ≤ _
  by_cases active : f.symm z ∈ K
  · obtain ⟨live,paid₀⟩ := actual z hz₀ active
    have point (r : ℕ) (hr : r ≤ k) (a b : X) :
        (w:ℝ)^r * ‖iteratedFDeriv ℝ r (fun t => G t a b) (π₀ z)‖ ≤ B*fee*‖a‖*‖b‖ := by
      have atPoint : ContDiffAt ℝ r G (π₀ z) :=
        (paid₀.smooth.contDiffAt (op.mem_nhds (maps live))).of_le (by simp)
      have item := bilinear_coefficient_jet_norm_le atPoint a b
      refine (mul_le_mul_of_nonneg_left item (pow_nonneg w.property.le _)).trans ?_
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (paid₀.budget.2.2 r (hr.trans hk) _ (mem_singleton _))
          (norm_nonneg _)) (norm_nonneg _)
    have pr := packetTransport_chart_jet op opened π₀ sm maps G paid₀.smooth z live k
      w T (B*fee) w.property hw (zero_le_one.trans hT) (mul_nonneg hB fp)
      (fun r h h' => changeCharts c s hs i j z hz (inclusion active) r h (by omega)) point u v
    rw [((near₀ z live).iteratedFDeriv ℝ k).eq_of_nhds]
    refine pr.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [←mul_assoc]
    have bound : packetTransportPrice T k ≤ top :=
      (le_abs_self _).trans (Finset.single_le_sum (f:=fun l => |packetTransportPrice T l|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound hB) fp
  · rw [((dead z hz₀ active).iteratedFDeriv ℝ k).eq_of_nhds]
    simpa only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero] using nonneg
#print axioms measured_compact_observer

end FreshRadialWindow
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
