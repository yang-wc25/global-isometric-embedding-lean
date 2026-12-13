import CriticalEmbedding.Feedback.PrimaryCounting
import CriticalEmbedding.Feedback.SelectedGridFailure
import CriticalEmbedding.Feedback.FundedRoomTensor

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Phase1
  Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M idx S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The funded partition is fixed before the centers and the old chart
before the state. The block cap pays the width of the actual smoothing
pair, so the comparison in every material window has the original row bound. -/
theorem FundedUpdatedRoomRows.at_reached_sites
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedUpdatedRoomRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (r : ℕ) (l : ↥rooms),
        let i := chart l
        let ep := ag.nativeCharts c s i
        let f₀ := nativeReferenceMap ag c s F i
        ∃ (old : NormalMeanChart S q F ep ((s:ℝ)*μ))
          (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
          (gainF : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
          old.support = ep '' tsupport (part l) ∧ old.stress = j ∧
          old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
          old.row = physicalMaterialShapeRow j μ f₀ ef gainF ∧
          ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (p : PhysicalIterationState (n:=n) (M:=M)),
            p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
            ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
            let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
            let fbar := nativeReferenceMap ag c s site.reference i
            let moved := carrierTransportedFrame f₀ fbar ef
            ∃ upd : NormalMeanChart S q site.reference ep ((s:ℝ)*μ),
              upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
              upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
              upd.row = physicalMaterialShapeRow j μ fbar moved gainF ∧ ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ rowBound := by
  obtain ⟨rooms,chart,part,total,inside,updates⟩ := funded
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c r l i ep f₀
  obtain ⟨old,ef,gainF,support,stress,frame,row,move⟩ := updates (blocks.block r).grade c l
  refine ⟨old,ef,gainF,support,stress,frame,row,?_⟩
  intro hs budget p entry low sampling windows site
  let b := p.width*p.amplitude^(blocks.block r).ε
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (finiteExitCap_le_uniform ag blocks budget guard hg r)) p.width_pos p.width_le_one
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have placement : site.reference = physicalSourceComparison ag s (blocks.block r) g F μ p :=
    (physicalMixedSite_sourceComparison ag windows.geometry c s hs (blocks.block r) g F smooth μ hμ hμ₁
      r sampling.β sampling.beta_pos.le sampling.fine_width p windows.phase windows.wavelength).1
  rw [placement]
  exact move p low b width.1 width.2.1 width.2.2 demand

#print axioms CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.at_reached_sites

end CriticalEmbedding.Endpoint
end

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance reachedDemandFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance reachedDemandFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {n q : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- For the actual smoothed demand, place a normal field on every room
of one funded partition. Its strain accounts for precisely the part
outside the updated metric kernel, in the two original tangent slots. -/
theorem FundedUpdatedRoomRows.exists_reached_demand_means
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedUpdatedRoomRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (r : ℕ)
        (p : PhysicalIterationState (n:=n) (M:=M)),
        p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
        ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
        let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
        ∀ l : ↥rooms,
          let ep := ag.nativeCharts c s (chart l)
          ∃ (N : NormalMeanChart S q site.reference ep ((s:ℝ)*μ)) (P : QuarticMeanField n M),
            N.support = ep '' tsupport (part l) ∧ N.stress = j ∧
            (∀ x ∈ N.domain, ‖N.row x‖ ≤ rowBound) ∧ tsupport P.field ⊆ tsupport (part l) ∧
            let force := fun z ↦ part l (ep.symm z) • N.readGlobalMeanTensor site.demand z
            let read := fun u v z ↦
              let t := N.stress.symm (symmetricSquareProduct X u v)
              force z t - force z (N.kernelPart z t)
            NormalMeanReading site.reference ep ((s:ℝ)*μ) P N.domain read ∧
            ∀ z ∈ N.domain, ∀ u v : X,
              let t := N.stress.symm (symmetricSquareProduct X u v)
              quarticPacketComponent ep u v (linearStrain (I:=IM) ((s:ℝ)*μ) site.reference P.field) z +
                force z (N.kernelPart z t) = part l (ep.symm z)*quarticPacketComponent ep u v site.demand.val z := by
  obtain ⟨rooms,chart,part,total,inside,atRoom⟩ :=
    funded.at_reached_sites (κ:=κ) blocks g smooth hμ hμ₁ hg
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c hs budget r p entry low sampling windows site l ep
  obtain ⟨old,_,_,mapped,stress,_,_,move⟩ := atRoom c r l
  obtain ⟨N,_,supp,_,stress',_,_,price⟩ := move hs budget p entry low sampling windows
  have support : N.support = ep '' tsupport (part l) := supp.trans mapped
  have maximal : ep ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart (chart l)) (c (chart l)) s
  let σ := (s:ℝ)*μ
  let atlas₀ := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have current : ContMDiff IM 𝓘(ℝ,Y) ∞ (installedPosition F p.position σ) :=
    smooth.add (contMDiff_const_rescale _ p.smooth σ)
  have tensor := incoming_tensor_total_contMDiff g (installedPosition F p.position σ)
    current p.positive.ne' demand (originalTransferDemand_spec g _ σ p.amplitude p.positive)
  have pair := smoothedCorrectionPair_spec (blocks.block r).grade (p.width*p.amplitude^(blocks.block r).ε)
    atlas₀.part atlas₀.chart atlas₀.maximal atlas₀.subordinate atlas₀.cutoff (fun a ↦ (atlas₀.regular a).1)
    (fun a ↦ (atlas₀.regular a).2.1) (fun a ↦ (atlas₀.regular a).2.2) p.position p.smooth demand tensor
  have regular : ContDiffOn ℝ ∞ (chartTensorField ep site.demand.val) ep.target :=
    chartTensorField_contDiffOn ep maximal site.demand.val pair.2.2.2
  have native : ContDiffOn ℝ ∞ (N.readGlobalMeanTensor site.demand) N.domain := by
    rw [N.readGlobalMeanTensor_eq_fixedStressRead site.demand]
    exact (integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn (regular.mono N.inside)
  obtain ⟨P,placed,_,reading,balance⟩ := N.exists_funded_row_placement maximal site.smooth
    (mul_pos s.property hμ).ne' (part l) (part l).contMDiff (inside l) support
    (N.readGlobalMeanTensor site.demand) native
  refine ⟨N,P,support,stress'.trans stress,price,placed,reading,?_⟩
  intro z hz u v t
  rw [← N.readGlobalMeanTensor_slot site.demand z u v]
  exact balance z hz u v

#print axioms CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.exists_reached_demand_means

end CriticalEmbedding.Endpoint
end

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Phase1 Correction.Phase1 Correction.IntegerCarriers Convergence Convergence.Smoothing Installation
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M idx : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

/-- In arbitrary observing coordinates the difference between the actual
demand and the strain of one finite global mean is the partition-weighted
sum of the remaining kernel covectors on the transported tangent slots.
Retain the readings of precisely these summands on a common open window. -/
theorem FundedUpdatedRoomRows.exists_reached_demand_readings
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedUpdatedRoomRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (r : ℕ)
        (p : PhysicalIterationState (n:=n) (M:=M)),
        p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
        ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
        let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        let σ := (s:ℝ)*μ
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          let cnt := Fintype.card ↥rooms
          let name : Fin cnt ≃ ↥rooms := (Fintype.equivFin ↥rooms).symm
          let summands := fun i : Fin cnt ↦ means (name i)
          (finiteNormalMean Finset.univ summands).field = (finiteNormalMean Finset.univ means).field ∧
          (∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
            ∀ z ∈ ob.target, ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
              IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.reference ob σ (summands i) O (read i)) ∧
          ∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
            ∀ z ∈ ob.target, ∀ u v : X,
            quarticPacketComponent ob u v site.demand.val z -
              quarticPacketComponent ob u v (linearStrain (I:=IM) σ site.reference
                (finiteNormalMean Finset.univ means).field) z =
              ∑ l,
                let back := (owner l : M → X) ∘ (ob.symm : X → M)
                let J := fderiv ℝ back z
                let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
                part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t) := by
  obtain ⟨rooms,chart,part,total,inside,perState⟩ :=
    funded.exists_reached_demand_means (κ:=κ) blocks g smooth hμ hμ₁ hg
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c hs budget r p entry low sampling windows site owner σ
  have per := perState c hs budget r p entry low sampling windows
  let N (l : ↥rooms) : NormalMeanChart S q site.reference (owner l) σ := (per l).choose
  let means (l : ↥rooms) : QuarticMeanField n M := (per l).choose_spec.choose
  have info (l : ↥rooms) := (per l).choose_spec.choose_spec
  have src (l : ↥rooms) : tsupport (part l) ⊆ (owner l).source := inside l
  have maximal (l : ↥rooms) : owner l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart (chart l)) (c (chart l)) s
  refine ⟨N,means,fun l ↦ ⟨(info l).1,(info l).2.1,(info l).2.2.1,(info l).2.2.2.1⟩,?_⟩
  intro cnt name summands
  refine ⟨name.sum_comp (fun l : ↥rooms ↦ (means l).field),?_,?_⟩
  · intro ob valid z hz
    have perMean (i : Fin cnt) :
        ∃ (U : Set X) (read : X → X → X → ℝ), IsOpen U ∧ z ∈ U ∧
          ∀ W ⊆ U, NormalMeanReading site.reference ob σ (summands i) W read := by
      let l := name i
      have supp : ∀ x ∈ tsupport (means l).field, x ∈ (owner l).source ∧ owner l x ∈ (N l).support := by
        intro x hx
        have hit : x ∈ tsupport (part l) := (info l).2.2.2.1 hx
        refine ⟨src l hit,?_⟩
        rw [show (N l).support = owner l '' tsupport (part l) from (info l).1]
        exact ⟨x,hit,rfl⟩
      exact funded_reobserve_mean (site.smooth.of_le (by simp)) (maximal l) valid (means l)
        (N l).openDomain (N l).compact (N l).buffered supp (info l).2.2.2.2.1 z hz
    choose U read opened mem shrink using perMean
    refine ⟨⋂ i, U i,read,isOpen_iInter_of_finite opened,Set.mem_iInter.mpr mem,?_⟩
    intro i
    exact shrink i _ (fun _ hy ↦ Set.mem_iInter.mp hy i)
  intro ob valid z hz u v
  let x := ob.symm z
  let strain := fun l ↦ linearStrain (I:=IM) σ site.reference (means l).field
  let kernel := fun l ↦
    let back := (owner l : M → X) ∘ (ob.symm : X → M)
    let J := fderiv ℝ back z
    let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
    (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t)
  have piece (l : ↥rooms) : quarticPacketComponent ob u v (strain l) z =
      part l x * (quarticPacketComponent ob u v site.demand.val z - kernel l) := by
    by_cases hit : x ∈ tsupport (part l)
    · let e := owner l
      let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
      have active : e x ∈ (N l).domain :=
        (N l).buffered (by rw [show (N l).support = e '' tsupport (part l) from (info l).1]; exact ⟨x,hit,rfl⟩)
      have demand : quarticPacketComponent e (J u) (J v) site.demand.val (e x) =
          quarticPacketComponent ob u v site.demand.val z :=
        (quarticPacketComponent_chart_transition e ob (maximal l) valid site.demand.val z u v hz (src l hit)).symm
      have balance : quarticPacketComponent e (J u) (J v) (strain l) (e x) +
          part l (e.symm (e x))*kernel l =
          part l (e.symm (e x))*quarticPacketComponent e (J u) (J v) site.demand.val (e x) :=
        (info l).2.2.2.2.2 (e x) active (J u) (J v)
      rw [e.left_inv (src l hit),demand] at balance
      refine (quarticPacketComponent_chart_transition e ob (maximal l) valid (strain l) z u v hz (src l hit)).trans ?_
      rw [mul_sub]
      exact eq_sub_iff_add_eq.mpr balance
    · have off : x ∉ tsupport (means l).field := fun hx ↦ hit ((info l).2.2.2.1 hx)
      have curve := quarticMetricPath_off_support site.reference (means l).field x off
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)
      rw [deriv_actual_metric_path site.reference (means l).field site.smooth (means l).smooth] at curve
      change σ⁻¹ * metricCrossTerm (I:=IM) site.reference (means l).field x
        (inverseChartTangent ob z u) (inverseChartTangent ob z v) = _
      rw [curve,mul_zero,image_eq_zero_of_notMem_tsupport hit,zero_mul]
  have sumAt : quarticPacketComponent ob u v
      (linearStrain (I:=IM) σ site.reference (finiteNormalMean Finset.univ means).field) z =
      ∑ l, quarticPacketComponent ob u v (strain l) z :=
    (finite_normal_mean_strain Finset.univ means site.reference σ).2 x
      (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  change quarticPacketComponent ob u v site.demand.val z - quarticPacketComponent ob u v
    (linearStrain (I:=IM) σ site.reference (finiteNormalMean Finset.univ means).field) z =
    ∑ l, part l x * kernel l
  rw [sumAt]
  simp_rw [piece]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total x,one_mul,sub_sub_cancel]

#print axioms CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.exists_reached_demand_readings

/-- In arbitrary observing coordinates the difference between the actual
demand and the strain of one finite global mean is the partition-weighted
sum of the remaining kernel covectors on the transported tangent slots. -/
theorem FundedUpdatedRoomRows.exists_reached_demand_sum
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedUpdatedRoomRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (r : ℕ)
        (p : PhysicalIterationState (n:=n) (M:=M)),
        p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
        ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
        let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        let σ := (s:ℝ)*μ
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          ∀ (ob : OpenPartialHomeomorph M X), ob ∈ maximalAtlas IM ∞ M →
            ∀ z ∈ ob.target, ∀ u v : X,
            quarticPacketComponent ob u v site.demand.val z -
              quarticPacketComponent ob u v (linearStrain (I:=IM) σ site.reference
                (finiteNormalMean Finset.univ means).field) z =
              ∑ l,
                let back := (owner l : M → X) ∘ (ob.symm : X → M)
                let J := fderiv ℝ back z
                let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
                part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t) := by
  obtain ⟨rooms,chart,part,total,inside,perState⟩ :=
    funded.exists_reached_demand_readings (κ:=κ) blocks g smooth hμ hμ₁ hg
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c hs budget r p entry low sampling windows site owner σ
  obtain ⟨N,means,info,_,_,balance⟩ := perState c hs budget r p entry low sampling windows
  exact ⟨N,means,info,balance⟩

#print axioms CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.exists_reached_demand_sum

section ReachedKernelTests
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 220000

/-- The funded rooms give one finite list in every admitted state.
Its divided readings are simultaneous in each observer. All scalar
jets can be tested on the explicit partition sum of kernel readings. -/
theorem FundedUpdatedRoomRows.exists_funded_kernel_tests
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedUpdatedRoomRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (r : ℕ)
        (p : PhysicalIterationState (n:=n) (M:=M)),
        p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
        ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
        let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        let σ := (s:ℝ)*μ
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          let cnt := Fintype.card ↥rooms
          let name : Fin cnt ≃ ↥rooms := (Fintype.equivFin ↥rooms).symm
          let summands := fun i : Fin cnt ↦ means (name i)
          let K := fun (a : idx) (u v z : X) ↦
            let ob := site.chart a
            ∑ l,
              let back := (owner l : M → X) ∘ (ob.symm : X → M)
              let J := fderiv ℝ back z
              let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
              part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t)
          FundedPlacementTest site summands K := by
  obtain ⟨rooms,chart,part,total,inside,perState⟩ :=
    funded.exists_reached_demand_readings (κ:=κ) blocks g smooth hμ hμ₁ hg
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c hs budget r p entry low sampling windows site owner σ
  obtain ⟨N,means,info,same,observed,balance⟩ := perState c hs budget r p entry low sampling windows
  refine ⟨N,means,info,?_⟩
  intro cnt name summands K
  let P := finiteNormalMean Finset.univ summands
  have output : P.field = (finiteNormalMean Finset.univ means).field := same
  have valid (a : idx) : site.chart a ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have raw (a : idx) (u v y : X) (hy : y ∈ (site.chart a).target) :
      quarticPacketComponent (site.chart a) u v site.demand.val y -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.σ site.reference P.field) y = K a u v y := by
    rw [output]
    exact balance (site.chart a) (valid a) y hy u v
  refine ⟨?_,?_,?_⟩
  · intro a z hz
    have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
    obtain ⟨O,read,op,hit,pieces⟩ := observed (site.chart a) (valid a) z target
    exact ⟨O,read,op,hit,fun i ↦ NormalMeanReading.funded_divide site a (pieces i)⟩
  · intro a z hz u v
    rw [funded_divided_strain site]
    exact raw a u v z hz
  intro a z hz u v k fee
  exact funded_reached_kernel_jet_iff (g:=g) blocks smooth hμ hμ₁ c s hs p sampling windows
    P a z hz u v (K a u v) (raw a u v) k fee

#print axioms CriticalEmbedding.Endpoint.FundedUpdatedRoomRows.exists_funded_kernel_tests
end ReachedKernelTests


end CriticalEmbedding.Endpoint
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedActualExcess
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
open scoped Classical
open Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedActualFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedActualFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 150000

variable {idx J F M : Type*} {S : Type} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (collar : MaterialPhaseCollar ag (spatialObservedPriceGeometry ag).window)
  (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n)
  (heightMap : M → E ((n-2)*(n-1)/2)) (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
  (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)


/-- The first room solves the demand, the second solves the negative Gram
of that very answer. All row data are retained, including their germs. -/
theorem SelectedGridFailureWithOrigin.actual_room_pair
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (failed : SelectedGridFailureWithOrigin (q:=q) j dual basis ag collar g h7 heightMap chord gap
      L α guard hg rowBound origin plan blocks r t target tag src)
    {k : ℕ} (bought : FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r)) :
  let geometry := spatialObservedPriceGeometry ag
  let grade := fun k : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (k+1))
  let rates := fun k (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse k i)
  let sampling := fun k ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry k
    (grade k) (rates k) (plan.seed k)
  let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry k
    (grade k) (plan.inverse k) (plan.seed k)
  let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  ObservedQuarticBlockPrices blocks (fun k ↦ quarticBlockComparisonPrice (grade k) (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k)) ∧
  ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
    2 ≤ I.K ∧ Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound ∧
    let c := origin blocks h Fstar s μ
    ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ),
      (∀ k, 0 < budget k ∧ finiteExitCap ag blocks budget guard hg k ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan k) ∧
      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
        g Fstar μ L α h budget guard hg ∧
      let β := fun k ↦ (sampling k).β
      let σ := (s:ℝ)*μ
      let limitAt := finiteExitCap ag blocks budget guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
      let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
      ∃ p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
        sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ limitAt r ∧
        limitAt r ≤ t ∧ ‖p.low ag c s‖ < guard ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ fundedReferencePrice ag L guard)
          (fun _ _ ↦ fundedReferencePrice ag L guard) r p ∧
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        let m := grade r
        let P := sampling r
        let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r
        let fourth := installedSpatialGramRate (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
        (fourth.coefficient:ℝ)*p.amplitude^(blockExponent r/64) ≤ min (target:ℝ) 1 ∧
        FundedBandRows ag P (plan.seed r).buffered (allQuarticOrders blocks depth r) L target site ∧
        ¬ FundedQuietDemand site r m (plan.seed r) ∧
        (∀ phase wave, FundedNormalTest (q:=q) j dual basis site phase wave r m
          (plan.inverse r) (plan.seed r)) ∧
        FundedSlotViolation ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) tag ∧
        FundedEntrySource ag I c s hs blocks μ guard hg budget β K fee h hp hsmall r p tag
          (((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n) target src ∧
        FundedPhysicalDefect ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) ∧
        (1 ≤ ((plan.seed r).meanError 0:ℝ) → FundedDemandTest site r m (plan.seed r)) ∧
        (∃ b : {t : ℝ // 0 < t},
          (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks.block r).ε P.detLoss fraction ∧
          (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ ag.radius ∧ 2*materialGridRadius n b ≤ collar.radius ∧
          (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (site.amplitude^y) ≤ b) ∧
          (∀ Δ : ℝ, site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)*Δ →
            materialGridRadius n b ≤ (commonMaterialSpectralFraction
              (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)):ℝ)*Δ) ∧
          (∀ (i : Fin 3) (Δ : ℝ), site.amplitude^P.detLoss ≤ ((plan.seed r).determinant i:ℝ)*Δ →
            (b:ℝ) ≤ Δ ∧ materialGridRadius n b ≤
              ((plan.kernel r i).spectralFraction j dual basis (plan.inverse r i):ℝ)*Δ) ∧
          ∀ o : idx → E n, ∃ box : Finset (Fin n → ℤ),
            ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
            (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤
              Fintype.card idx*2^n) ∧
            SelectedSpatialSourceObstruction (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box ∧
            FailedSpatialSourceReturn (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box (target:ℝ)) ∧
        ∃ (rooms : Finset M) (chart : ↥rooms → idx)
          (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
          (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          let cnt := Fintype.card ↥rooms
          let name : Fin cnt ≃ ↥rooms := (Fintype.equivFin ↥rooms).symm
          let summands := fun i : Fin cnt ↦ means (name i)
          let kernelCheck := fun (a : idx) (u v z : X) ↦
            let ob := site.chart a
            ∑ l,
              let back := (owner l : M → X) ∘ (ob.symm : X → M)
              let J := fderiv ℝ back z
              let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
              part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t)
          FundedPlacementTest site summands kernelCheck ∧
          FundedPlacementViolation site summands kernelCheck r m (P.β+P.η) (plan.seed r) ∧
          (∀ l z, (N l).metric z = (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) ∧
          FundedOwnerFormula site part owner N site.demand means ∧
          let placed := finiteNormalMean Finset.univ summands
          ∃ returned : ↥rooms → QuarticMeanField n M,
            FundedOwnerFormula site part owner N (fundedNegativeGram placed) returned ∧
            (¬ Nonempty (FundedFourthPlacement site r m (plan.seed r) placed.field) →
              FundedFourthRoomExcess site part owner N placed r m (plan.seed r) returned) := by
  classical
  intro geometry grade rates sampling book K fee depth windows
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh⟩ := failed
  let c := origin blocks h Fstar s μ
  obtain ⟨rooms,chart,part,total,inside,atRoom⟩ :=
    rows.at_reached_sites (κ:=Key) blocks g smooth hμ hμ₁ hg
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
  let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
  have per (l : ↥rooms) : ∃ model : NormalMeanChart S q site.reference (owner l) site.σ,
      model.support = owner l '' tsupport (part l) ∧ model.stress = j ∧
      (∀ x ∈ model.domain, ‖model.row x‖ ≤ rowBound) := by
    obtain ⟨old,_,_,mapped,stress,_,_,move⟩ := atRoom c r l
    obtain ⟨model,_,supp,_,stress',_,_,price⟩ := move hs budget p small low.le (sampling r) windows
    exact ⟨model,supp.trans mapped,stress'.trans stress,price⟩
  choose physical info using per
  let N := fun l : ↥rooms ↦ (physical l).fundedOrthogonal
  have valid (l : ↥rooms) : owner l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart (chart l)) (c (chart l)) s
  have regular (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target := by
    let σ := (s:ℝ)*μ
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    have current : ContMDiff IM 𝓘(ℝ,Y) ∞ (installedPosition Fstar p.position σ) :=
      smooth.add (contMDiff_const_rescale _ p.smooth σ)
    have tensor := incoming_tensor_total_contMDiff g (installedPosition Fstar p.position σ)
      current p.positive.ne' demand (originalTransferDemand_spec g _ σ p.amplitude p.positive)
    have pair := smoothedCorrectionPair_spec (blocks.block r).grade (p.width*p.amplitude^(blocks.block r).ε)
      atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun i ↦ (atlas.regular i).1)
      (fun i ↦ (atlas.regular i).2.1) (fun i ↦ (atlas.regular i).2.2) p.position p.smooth demand tensor
    exact chartTensorField_contDiffOn e he site.demand.val pair.2.2.2
  obtain ⟨means,first,test,returned,second,supply⟩ :=
    funded_room_pair site part owner N total inside valid (fun l ↦ (info l).1) regular r (grade r) (plan.seed r)
  let phase : Key → M → ℝ := fun _ _ ↦ 0
  let wave : Key → ℝ := fun _ ↦ 0
  have violation := FundedPlacementTest.failed (q:=q) test j dual basis phase wave r (grade r)
    (plan.inverse r) (plan.seed r) rfl bought.2.2.1 bought.1 (obstruction phase wave)
  refine ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh,rooms,chart,part,total,inside,N,means,
    fun l ↦ ⟨(info l).1,(info l).2.1,(info l).2.2,(first l).1⟩,test,violation,fun _ _ ↦ rfl,first,returned,second,?_⟩
  intro lost
  by_contra quiet
  obtain ⟨last,_⟩ := supply quiet
  exact lost ⟨last⟩

#print axioms SelectedGridFailureWithOrigin.actual_room_pair

/-- Read a concrete finite family of normal fields on the same
installation and the same recorded state as the failed history.
The threshold buys the full velocity sum and the high fourth orders.
Every price appearing here belongs to the already chosen stage. -/
theorem SelectedGridFailureWithOrigin.actual_excess
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (failed : SelectedGridFailureWithOrigin (q:=q) j dual basis ag collar g h7 heightMap chord gap
      L α guard hg rowBound origin plan blocks r t target tag src)
    {k : ℕ} (bought : FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r)) :
  let geometry := spatialObservedPriceGeometry ag
  let grade := fun k : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (k+1))
  let rates := fun k (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse k i)
  let sampling := fun k ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry k
    (grade k) (rates k) (plan.seed k)
  let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry k
    (grade k) (plan.inverse k) (plan.seed k)
  let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  ObservedQuarticBlockPrices blocks (fun k ↦ quarticBlockComparisonPrice (grade k) (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k)) ∧
  ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
    2 ≤ I.K ∧ Endpoint.FundedUpdatedRoomRows ag j q Fstar s μ guard rowBound ∧
    let c := origin blocks h Fstar s μ
    ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ),
      (∀ k, 0 < budget k ∧ finiteExitCap ag blocks budget guard hg k ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan k) ∧
      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
        g Fstar μ L α h budget guard hg ∧
      let β := fun k ↦ (sampling k).β
      let σ := (s:ℝ)*μ
      let limitAt := finiteExitCap ag blocks budget guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
      let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
      ∃ p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
        sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ limitAt r ∧
        limitAt r ≤ t ∧ ‖p.low ag c s‖ < guard ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ fundedReferencePrice ag L guard)
          (fun _ _ ↦ fundedReferencePrice ag L guard) r p ∧
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        let m := grade r
        let P := sampling r
        let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r
        let fourth := installedSpatialGramRate (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
        (fourth.coefficient:ℝ)*p.amplitude^(blockExponent r/64) ≤ min (target:ℝ) 1 ∧
        FundedBandRows ag P (plan.seed r).buffered (allQuarticOrders blocks depth r) L target site ∧
        ¬ FundedQuietDemand site r m (plan.seed r) ∧
        (∀ phase wave, FundedNormalTest (q:=q) j dual basis site phase wave r m
          (plan.inverse r) (plan.seed r)) ∧
        FundedSlotViolation ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) tag ∧
        FundedEntrySource ag I c s hs blocks μ guard hg budget β K fee h hp hsmall r p tag
          (((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n) target src ∧
        FundedPhysicalDefect ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) ∧
        (1 ≤ ((plan.seed r).meanError 0:ℝ) → FundedDemandTest site r m (plan.seed r)) ∧
        (∃ b : {t : ℝ // 0 < t},
          (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks.block r).ε P.detLoss fraction ∧
          (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ ag.radius ∧ 2*materialGridRadius n b ≤ collar.radius ∧
          (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (site.amplitude^y) ≤ b) ∧
          (∀ Δ : ℝ, site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)*Δ →
            materialGridRadius n b ≤ (commonMaterialSpectralFraction
              (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)):ℝ)*Δ) ∧
          (∀ (i : Fin 3) (Δ : ℝ), site.amplitude^P.detLoss ≤ ((plan.seed r).determinant i:ℝ)*Δ →
            (b:ℝ) ≤ Δ ∧ materialGridRadius n b ≤
              ((plan.kernel r i).spectralFraction j dual basis (plan.inverse r i):ℝ)*Δ) ∧
          ∀ o : idx → E n, ∃ box : Finset (Fin n → ℤ),
            ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
            (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤
              Fintype.card idx*2^n) ∧
            SelectedSpatialSourceObstruction (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box ∧
            FailedSpatialSourceReturn (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box (target:ℝ)) ∧
        ∃ (rooms : Finset M) (chart : ↥rooms → idx)
          (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
          (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          let cnt := Fintype.card ↥rooms
          let name : Fin cnt ≃ ↥rooms := (Fintype.equivFin ↥rooms).symm
          let summands := fun i : Fin cnt ↦ means (name i)
          let kernelCheck := fun (a : idx) (u v z : X) ↦
            let ob := site.chart a
            ∑ l,
              let back := (owner l : M → X) ∘ (ob.symm : X → M)
              let J := fderiv ℝ back z
              let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
              part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t)
          FundedPlacementTest site summands kernelCheck ∧
          FundedPlacementViolation site summands kernelCheck r m (P.β+P.η) (plan.seed r) := by
  classical
  intro geometry grade rates sampling book K fee depth windows
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh,rooms,chart,part,total,inside,N,means,
    info,test,violation,_⟩ := SelectedGridFailureWithOrigin.actual_room_pair (q:=q)
      j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src
      failed bought
  exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh,rooms,chart,part,total,inside,N,means,
    info,test,violation⟩

#print axioms SelectedGridFailureWithOrigin.actual_excess
end FundedActualExcess


end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

private theorem registered_floor_box {A J : Type*} [Fintype J]
    (I : Finset A) (tag : A → J) (index : A → Fin n → ℤ)
    (unique : Injective (fun a ↦ (tag a, index a)))
    (coordinate : J → Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (bound : ∀ a ∈ I, ∀ j, |coordinate (tag a) j - (index a j : ℝ)| ≤ R) :
    (I.card : ℝ) ≤ Fintype.card J * (2 * R + 1) ^ n := by
  classical
  let gap (a : ↥I) (j : Fin n) := ⌊coordinate (tag a.val) j + R⌋ - index a.val j
  have rangeGap (a : ↥I) (j) : 0 ≤ gap a j ∧ (gap a j).toNat ≤ ⌊2*R⌋₊ := by
    obtain ⟨lo,hi⟩ := abs_le.mp (bound a.val a.property j)
    have nonneg : 0 ≤ gap a j := sub_nonneg.mpr (Int.le_floor.mpr (by linarith only [lo]))
    refine ⟨nonneg, Nat.le_floor ?_⟩
    have castGap : ((gap a j).toNat : ℝ) = (gap a j : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ ↦ (t : ℝ)) (Int.toNat_of_nonneg nonneg)
    rw [castGap]
    dsimp only [gap]
    rw [Int.cast_sub]
    linarith only [hi,Int.floor_le (coordinate (tag a.val) j + R)]
  let address (a : ↥I) : J × (Fin n → Fin (⌊2*R⌋₊+1)) :=
    (tag a.val, fun j ↦ ⟨(gap a j).toNat,Nat.lt_succ_of_le (rangeGap a j).2⟩)
  have inj : Injective address := by
    intro a b eq
    have tags : tag a.val = tag b.val := congrArg Prod.fst eq
    apply Subtype.ext
    apply unique
    apply Prod.ext tags
    funext j
    have x : (gap a j).toNat = (gap b j).toNat :=
      congrArg (fun p : J × (Fin n → Fin (⌊2*R⌋₊+1)) ↦ (p.2 j).val) eq
    have same : gap a j = gap b j := by
      have p := (rangeGap a j).1
      have q := (rangeGap b j).1
      omega
    dsimp only [gap] at same
    rw [tags] at same
    change index a.val j = index b.val j
    omega
  have count : I.card ≤ Fintype.card J * (⌊2*R⌋₊+1)^n := by
    simpa using
      Fintype.card_le_of_injective address inj
  have cast : (I.card:ℝ) ≤ Fintype.card J * ((⌊2*R⌋₊:ℝ)+1)^n := by exact_mod_cast count
  exact cast.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.floor_le (by positivity : 0 ≤ 2*R)) le_rfl) n) (Nat.cast_nonneg _))

theorem registered_floor_site_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 1)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e)
          (congrArg (fun p : (↥kept × Fin sheets × Fin angles) × (Fin n → ℤ) ↦ p.2) e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := registered_floor_box (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Replace the local witness of a primary receipt by the floor of
the announced price. Both counts still use the identical region. -/
theorem MixedPhysicalWeight.primary_floor_caps (U : Weight) (B : Set M) (price : ℝ)
    (paid : ∃ k : ℕ, (k:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ k ∧
      (U.occupiedLetters B).card ≤ k) :
    (⌊price⌋₊:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ ⌊price⌋₊ ∧
      (U.occupiedLetters B).card ≤ ⌊price⌋₊ := by
  obtain ⟨k,cost,modes,letters⟩ := paid
  have fit : k ≤ ⌊price⌋₊ := Nat.le_floor cost
  exact ⟨Nat.floor_le ((Nat.cast_nonneg k).trans cost),modes.trans fit,letters.trans fit⟩

namespace RegisteredGridSpectrum
/-- A price on the twice enlarged primary regions gives a single
integer budget for the active cells and a real bound for the bill.
An empty set of cells requires no assumption on the sign of the price. -/
theorem count_from_primary_real [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (cover : MixedPrimaryCover L U)
    (room w₂ w₃ : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (source : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells) (price : ℝ)
    (cap : ∀ c ∈ cells, ((U.occupiedModes
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card:ℝ) ≤ price) :
    slots.card ≤ cells.card * (1+2*⌊price⌋₊)^(i.val+2) ∧
    (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^(i.val+2) := by
  have bound := G.count_from_primary cover room w₂ w₃ second third source slots cells used
    ⌊price⌋₊ (fun c hc ↦ Nat.le_floor (cap c hc))
  refine ⟨bound,?_⟩
  have cast : (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*(⌊price⌋₊:ℝ))^(i.val+2) := by
    exact_mod_cast bound
  refine cast.trans ?_
  by_cases h : cells = ∅
  · simp [h]
  obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
  have hp : 0 ≤ price := (Nat.cast_nonneg _).trans (cap c hc)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.floor_le hp) (by norm_num))) _)
    (Nat.cast_nonneg _)

/-- Consume the per-cell conclusions of the coarse primary purchase.
No common choice of the local integer witnesses is required. -/
theorem count_from_primary_receipts [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (cover : MixedPrimaryCover L U)
    (room w₂ w₃ : Cut → Set M)
    (second : 1 ≤ i.val → V.carriedByRooms w₂ (fun c ↦ U.occupiedLetters (room c)))
    (third : 2 ≤ i.val → Z.carriedByRooms w₃ (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)))
    (source : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U V Z i (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells) (price : ℝ)
    (paid : ∀ c ∈ cells,
      let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
      ∃ k : ℕ, (k:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ k ∧ (U.occupiedLetters B).card ≤ k) :
    (∀ c ∈ cells,
      let B := returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))
      (⌊price⌋₊:ℝ) ≤ price ∧ (U.occupiedModes B).card ≤ ⌊price⌋₊ ∧
        (U.occupiedLetters B).card ≤ ⌊price⌋₊) ∧
    slots.card ≤ cells.card * (1+2*⌊price⌋₊)^(i.val+2) ∧
    (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^(i.val+2) := by
  have common (c : Cut) (hc : c ∈ cells) := U.primary_floor_caps
    (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c))) price (paid c hc)
  refine ⟨common,G.count_from_primary_real cover room w₂ w₃ second third source slots cells used price ?_⟩
  intro c hc
  obtain ⟨cost,modes,_⟩ := common c hc
  exact (Nat.cast_le.mpr modes).trans cost

#print axioms count_from_primary_real
#print axioms count_from_primary_receipts
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "IM" => 𝓘(ℝ,E n)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

namespace RegisteredGridSpectrum

/-- A room can extend beyond the actual cutoff support. Only its
occupied letters, for the weights used at this order, are needed. -/
theorem on_rooms_palette_subset (L : Site) (U V Z : Weight) (i : Fin 3)
    (first : U.hasLetterOrder 1) (second : 1 ≤ i.val → V.hasLetterOrder 2)
    (third : 2 ≤ i.val → Z.hasLetterOrder 3)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) (c : Cut) :
    (on_rooms L U V Z i first second third chart part inside).palette c ⊆
      occupiedFeedbackPalette U V Z i (room c) := by
  have spec := on_rooms_spec L U V Z i first second third chart part inside
  rw [(spec.2.2 c).2]
  have keep (W : Weight) (k : ℕ) :
      (if k ≤ i.val then W.occupiedLetters (tsupport (part c)) else ∅) ⊆
        (if k ≤ i.val then W.occupiedLetters (room c) else ∅) := by
    by_cases h : k ≤ i.val
    · simpa only [if_pos h] using W.occupiedLetters_mono (sub c)
    · simp [h]
  exact Finset.union_subset_union
    (Finset.union_subset_union (U.occupiedLetters_mono (sub c)) (keep V 1)) (keep Z 2)

/-- Placement of both quadratures of the second output suffices to
trace its letters to the primary field in the corresponding room. -/
theorem second_return_carried (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room window : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) :
    let G := secondPriceGrid L U cover chart part inside
    ∀ (v : Fin G.count → ℝ) (P : QuarticMeanField n M)
      (p : Fin G.count → QuarticModeField n M),
      (∀ a, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        window (mixedGridCell G.labels a)) →
      (G.pricedReturn v P p).carriedByRooms window (fun c ↦ U.occupiedLetters (room c)) := by
  intro G v P p placed
  refine G.output_carried v P p window (fun c ↦ U.occupiedLetters (room c)) ?_ placed
  intro c
  simpa [occupiedFeedbackPalette] using
    on_rooms_palette_subset L U U U 0 cover.hasLetterOrder
      (fun h ↦ False.elim (Nat.not_succ_le_self 0 h))
      (fun h ↦ False.elim (Nat.not_succ_le_self 0 ((Nat.le_succ 1).trans h)))
      chart part inside room sub c

/-- The third output uses the primary and the actual second field. -/
theorem third_return_carried (L : Site) (U V : Weight) (cover : MixedPrimaryCover L U)
    (two : V.hasLetterOrder 2)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room window : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c) :
    let G := thirdPriceGrid L U V cover two chart part inside
    ∀ (w : Fin G.count → ℝ) (Q : QuarticMeanField n M)
      (q : Fin G.count → QuarticModeField n M),
      (∀ a, tsupport (q a).realField ∪ tsupport (q a).imagField ⊆
        window (mixedGridCell G.labels a)) →
      (G.pricedReturn w Q q).carriedByRooms window
        (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)) := by
  intro G w Q q placed
  refine G.output_carried w Q q window
    (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c)) ?_ placed
  intro c
  simpa [occupiedFeedbackPalette] using
    on_rooms_palette_subset L U V U 1 cover.hasLetterOrder (fun _ ↦ two)
      (fun h ↦ False.elim (Nat.not_succ_le_self 1 h)) chart part inside room sub c

/-- One primary price controls every active selection of the fourth
spectrum. Use the very windows in which the two returns were placed. -/
theorem fourth_count_of_placed_returns (L : Site) (U : Weight) (cover : MixedPrimaryCover L U)
    (chart : Cut → idx) (part : SmoothPartitionOfUnity Cut IM M univ)
    (inside : ∀ c, tsupport (part c) ⊆ (L.chart (chart c)).source)
    (room w₂ w₃ : Cut → Set M) (sub : ∀ c, tsupport (part c) ⊆ room c)
    (price : ℝ) (cap : ∀ c, ((U.occupiedModes
      (returnSourceRegion room w₂ (returnSourceRegion room w₃ (room c)))).card:ℝ) ≤ price) :
    ∀ (v : Fin (secondPriceGrid L U cover chart part inside).count → ℝ) (P : QuarticMeanField n M)
      (p : Fin (secondPriceGrid L U cover chart part inside).count → QuarticModeField n M),
      (∀ a, tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        w₂ (mixedGridCell (secondPriceGrid L U cover chart part inside).labels a)) →
      ∀ (w : Fin (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).count → ℝ) (Q : QuarticMeanField n M)
        (q : Fin (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).count → QuarticModeField n M),
        (∀ a, tsupport (q a).realField ∪ tsupport (q a).imagField ⊆
          w₃ (mixedGridCell (thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).labels a)) →
        ∀ (slots : Finset (Fin (fourthPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).count)) (cells : Finset Cut),
          (∀ a ∈ slots, mixedGridCell (fourthPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).pricedReturn w Q q) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) ((thirdPriceGrid L U ((secondPriceGrid L U cover chart part inside).pricedReturn v P p) cover ((secondPriceGrid L U cover chart part inside).hasLetterOrder v P p) chart part inside).hasLetterOrder w Q q) chart part inside).labels a ∈ cells) →
          slots.card ≤ cells.card * (1+2*⌊price⌋₊)^4 ∧
          (slots.card:ℝ) ≤ (cells.card:ℝ) * (1+2*price)^4 := by
  intro v P p placed₂ w Q q placed₃ slots cells used
  let G₂ := secondPriceGrid L U cover chart part inside
  let V := G₂.pricedReturn v P p
  let G₃ := thirdPriceGrid L U V cover (G₂.hasLetterOrder v P p) chart part inside
  let Z := G₃.pricedReturn w Q q
  let G₄ := fourthPriceGrid L U V Z cover (G₂.hasLetterOrder v P p) (G₃.hasLetterOrder w Q q) chart part inside
  have second := second_return_carried L U cover chart part inside room w₂ sub v P p placed₂
  have third := third_return_carried L U V cover (G₂.hasLetterOrder v P p)
    chart part inside room w₃ sub w Q q placed₃
  exact G₄.count_from_primary_real cover room w₂ w₃ (fun _ ↦ second) (fun _ ↦ third)
    (on_rooms_palette_subset L U V Z 2 cover.hasLetterOrder
      (fun _ ↦ G₂.hasLetterOrder v P p) (fun _ ↦ G₃.hasLetterOrder w Q q)
      chart part inside room sub)
    slots cells used price (fun c _ ↦ cap c)

#print axioms on_rooms_palette_subset
#print axioms second_return_carried
#print axioms third_return_carried
#print axioms fourth_count_of_placed_returns
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

variable {κ idx S F Cut M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Word" => MixedIntegerWord κ idx S F n q
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

/-- Both quadratures of the purchased mixed word use the same folded
body. The mask may include a further cutoff inside the partition. -/
theorem registered_paid_folded_partition
    (word : {d : Word // 2 ≤ d.label.support.card})
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U V Z : Weight) (i : Fin 3)
    (part : SmoothPartitionOfUnity Cut IM M univ) (c : Cut)
    (mask : X → ℝ)
    (vanishes : ∀ y ∈ word.val.domain,
      part c ((L.chart word.val.source).symm y) = 0 → mask y = 0)
    (m depth : ℕ) (C K : ℝ) :
    let W := word.val.withFoldedSource j L U V Z i mask
    let e := L.chart W.source
    ∀ (op : IsOpen W.domain) (domain : W.domain ⊆ e.target)
      (inside : W.body ⊆ e.target)
      (paid : W.sourcePlaced j e L.G m depth L.slope L.amplitude C K),
      let piece := W.purchasedPiece j e L.G m depth L.slope L.amplitude C K op domain paid
      tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
        tsupport (part c) := by
  intro W e op domain inside paid piece
  have folded : e.symm '' W.body ⊆ tsupport (part c) :=
    mixedFoldedBody_subset_partition word.val j L U V Z i part c mask vanishes inside
  have held : tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
      e.symm '' W.body :=
    Set.union_subset piece.paid.realSupport piece.paid.imagSupport
  exact held.trans folded

/-- Use the selected grid cell itself as the mask. The slot must be
mixed, and the word must have its actual label and source chart. -/
theorem RegisteredGridSpectrum.paid_mixed_partition [Fintype Cut]
    {L : Site} {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut) (a : Fin G.count)
    (mixed : 2 ≤ (mixedGridLabel G.labels a).support.card)
    (word : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (named : word.label = mixedGridLabel G.labels a)
    (source : word.source = G.origin (mixedGridCell G.labels a))
    (m depth : ℕ) (C K : ℝ) :
    let c := mixedGridCell G.labels a
    let mask := fun y => G.partition c ((L.chart (G.origin c)).symm y)
    let W := word.withFoldedSource j L U V Z i mask
    let e := L.chart W.source
    ∀ (op : IsOpen W.domain) (domain : W.domain ⊆ e.target)
      (inside : W.body ⊆ e.target)
      (paid : W.sourcePlaced j e L.G m depth L.slope L.amplitude C K),
      let piece := W.purchasedPiece j e L.G m depth L.slope L.amplitude C K op domain paid
      tsupport piece.paid.mode.realField ∪ tsupport piece.paid.mode.imagField ⊆
        tsupport (G.partition c) := by
  intro c mask W e op domain inside paid piece
  have many : 2 ≤ word.label.support.card := by rw [named]; exact mixed
  have zero : ∀ y ∈ word.domain, G.partition c ((L.chart word.source).symm y) = 0 →
      mask y = 0 := by
    intro y _ h
    rw [source] at h
    exact h
  exact registered_paid_folded_partition ⟨word,many⟩ j L U V Z i G.partition c mask zero
    m depth C K op domain inside paid

#print axioms registered_paid_folded_partition
#print axioms RegisteredGridSpectrum.paid_mixed_partition
end CriticalEmbedding.Convergence
end


noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite κ idx n M
local notation "Weight" => MixedPhysicalWeight κ n M

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

/-- Pay for a displacement of C times the scaled mesh. The spatial
factor stays 9*T in each coordinate, with the enlargement paid in tags. -/
theorem registered_coarse_box_payment {T : ℝ} (ht : 1 ≤ T)
    (C rooms sheets angles : ℕ) :
    ((rooms*sheets*angles:ℕ):ℝ) * (2*(3*T+(C:ℝ)*T)+1)^n ≤
      (((C+1)^n*rooms*sheets*angles:ℕ):ℝ) * (9*T)^n := by
  have tp : 0 < T := zero_lt_one.trans_le ht
  have extra : 0 ≤ (C:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) tp.le
  have width : 2*(3*T+(C:ℝ)*T)+1 ≤ ((C:ℝ)+1)*(9*T) := by
    rw [add_mul,one_mul,mul_left_comm (C:ℝ) (9:ℝ) T]
    linarith only [ht,extra]
  calc
    _ ≤ ((rooms*sheets*angles:ℕ):ℝ) * (((C:ℝ)+1)*(9*T))^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) width n) (Nat.cast_nonneg _)
    _ = _ := by
      rw [mul_pow]
      push_cast
      ring

/-- The enlarged region uses the original loss exponent. Its extra
factor depends only on C and dimension, independently of the amplitude. -/
theorem registered_coarse_box_price {h β : ℝ} (positive : 0 < h) (small : h ≤ 1)
    (hβ : 0 ≤ β) (C rooms sheets angles : ℕ) :
    let T := h^(-(β+β))
    let rate := primaryGridCountRate n ((C+1)^n*rooms*sheets*angles) 2 2
    ((rooms*sheets*angles:ℕ):ℝ) * (2*(3*T+(C:ℝ)*T)+1)^n ≤
      (rate.coefficient:ℝ)*h^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro T rate
  have ht : 1 ≤ T := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge positive small
      (show -(β+β) ≤ (0:ℝ) by linarith only [hβ])
  exact (registered_coarse_box_payment (n:=n) ht C rooms sheets angles).trans_eq
    (CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.registered_primary_count_price (n:=n) positive hβ ((C+1)^n*rooms*sheets*angles))

/-- Count both quadratures in a region seen from a center for each tag.
The original halo and the observation spread are added before rounding. -/
theorem MixedPrimaryCover.occupied_price_on_coarse_region
    {L : Site} {U : Weight} (cover : MixedPrimaryCover L U) {J : Type*} [Fintype J]
    (B : Set M) (tag : Fin U.weight.count → J) (origin center : J → X)
    (mesh : J → {s : ℝ // 0 < s}) (index : Fin U.weight.count → Fin n → ℤ)
    (sheet angle : Fin U.weight.count → ℕ)
    (unique : Injective (fun a ↦ (tag a,sheet a,angle a,index a)))
    (kept : Finset J) (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B → tag a ∈ kept)
    (hs : ∀ a, sheet a < sheets) (ha : ∀ a, angle a < angles)
    (β : ℝ) (hβ : 0 ≤ β) (C : ℕ)
    (halo : ∀ a, ∀ y ∈ cover.body a, ∀ j,
      |(y - nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) j| ≤
        (mesh (tag a) : ℝ) * (3*L.amplitude^(-(β+β))))
    (spread : ∀ a, ∀ y ∈ cover.body a, (L.chart (cover.source a)).symm y ∈ B →
      ∀ j, |(center (tag a) - y) j| ≤ (mesh (tag a) : ℝ) *
        ((C:ℝ)*L.amplitude^(-(β+β)))) :
    let rate := primaryGridCountRate n ((C+1)^n*rooms*sheets*angles) 2 2
    ((U.occupiedModes B).card:ℝ) ≤
      (rate.coefficient:ℝ)*L.amplitude^(-((rate.loss*⟨β,hβ⟩:ℝ≥0):ℝ)) := by
  intro rate
  let T := L.amplitude^(-(β+β))
  have tp : 0 < T := Real.rpow_pos_of_pos L.positive _
  let coord (j : J) : Fin n → ℝ := ((mesh j:ℝ)⁻¹ • (center j - origin j))
  have keeps (a) (ha₀ : a ∈ U.occupiedModes B) : tag a ∈ kept := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have incl : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := incl
    exact active a y hy hx
  have close (a) (ha₀ : a ∈ U.occupiedModes B) :
      ∀ j, |coord (tag a) j - (index a j:ℝ)| ≤ 3*T+(C:ℝ)*T := by
    obtain ⟨_,x,hx,used⟩ := Finset.mem_filter.mp ha₀
    have bodyHit : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      used.elim (fun h ↦ cover.realBody a h) (fun h ↦ cover.imagBody a h)
    obtain ⟨y,hy,rfl⟩ := bodyHit
    apply primaryGrid_coordinate_bound (origin (tag a)) (center (tag a)) (mesh (tag a)) (index a)
    intro j
    let site := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
    have split : center (tag a) - site = (y - site) + (center (tag a) - y) := by abel
    change |(center (tag a) - site) j| ≤ _
    rw [split,PiLp.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (halo a y hy j) (spread a y hy hx j))
  have paid := registered_floor_site_count (U.occupiedModes B) kept tag sheet angle index unique
    rooms sheets angles size keeps (fun a _ ↦ hs a) (fun a _ ↦ ha a)
    coord (radius:=3*T+(C:ℝ)*T) (by positivity) close
  exact paid.trans (registered_coarse_box_price (n:=n) L.positive L.small hβ C rooms sheets angles)

#print axioms registered_coarse_box_payment
#print axioms registered_coarse_box_price
#print axioms MixedPrimaryCover.occupied_price_on_coarse_region
end CriticalEmbedding.Convergence
end



noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Pos" => {t : ℝ // 0 < t}

/-- A fixed compact smooth function pays for all its centered rescalings.
The order zero estimate is included, even outside the original support. -/
private theorem registered_plateau_rescaling {n : ℕ} (N : ℕ)
    (f : CriticalEmbedding.E n → ℝ) (reg : ContDiff ℝ ∞ f) (cc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ (x₀ : CriticalEmbedding.E n) (b : Pos),
      ForcingJet N b univ univ (fun y ↦ f (x₀+(b:ℝ)⁻¹ • y)) C := by
  have compact : IsCompact (tsupport f) := cc
  obtain ⟨cost,nn,jet⟩ := GlobalEmbedding.Initialization.exists_compact_smooth_derivative_bounds
    compact isOpen_univ (Set.subset_univ _) f reg.contDiffOn
  let C := ∑ k ∈ Finset.range (N+1), cost k
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ nn k
  have price (k : ℕ) (hk : k ≤ N) (z : CriticalEmbedding.E n) :
      ‖iteratedFDeriv ℝ k f z‖ ≤ C := by
    by_cases active : z ∈ tsupport f
    · exact (jet k z active).trans (Finset.single_le_sum (fun l _ ↦ nn l)
        (by simpa using hk : k ∈ Finset.range (N+1)))
    have eq := (notMem_tsupport_iff_eventuallyEq.mp active).iteratedFDeriv ℝ k
    rw [eq.eq_of_nhds]
    cases k with
    | zero =>
      change ‖iteratedFDeriv ℝ 0 (0 : CriticalEmbedding.E n → ℝ) z‖ ≤ C
      simpa only [norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero] using hC
    | succ k =>
      change ‖iteratedFDeriv ℝ (k+1) (fun _ : CriticalEmbedding.E n ↦ (0:ℝ)) z‖ ≤ C
      simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (0:ℝ),Pi.zero_apply,norm_zero] using hC
  refine ⟨⟨C,hC⟩,?_⟩
  intro x₀ b
  have smooth : ContDiff ℝ ∞ (fun y : CriticalEmbedding.E n ↦ f (x₀+(b:ℝ)⁻¹ • y)) :=
    reg.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨smooth.contDiffOn,smooth.contDiffOn.of_le (by simp),hC,?_⟩
  intro k hk y _
  rw [GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling f x₀ b.property.ne' k y,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr b.property.le) _)]
  calc
    _ = ‖iteratedFDeriv ℝ k f (x₀+(b:ℝ)⁻¹ • y)‖ := by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ b.property.ne',one_pow,one_mul]
    _ ≤ _ := price k hk _

/-- The model cutoff is chosen before either the center or the spacing.
Its plateau contains a neighborhood of the entire inner closed ball. -/
theorem exists_registered_ball_plateau_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : CriticalEmbedding.E n) (b : Pos),
      ∃ χ : CriticalEmbedding.E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Metric.ball c (materialGridRadius n b) ∧
        (∀ z ∈ Metric.closedBall c (Real.sqrt (n:ℝ)*(b:ℝ)), χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
        ForcingJet N b univ univ χ C := by
  let r := Real.sqrt (n:ℝ)
  have inside : Metric.closedBall (0 : CriticalEmbedding.E n) r ⊆ Metric.ball 0 (r+1) := by
    intro z hz
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  obtain ⟨f,V,reg,cc,supp,_,op,sub,flat⟩ :=
    Smoothing.exists_buffer_cutoff (isCompact_closedBall (0 : CriticalEmbedding.E n) r)
      Metric.isOpen_ball inside
  obtain ⟨C,paid⟩ := registered_plateau_rescaling N f reg cc
  refine ⟨C,?_⟩
  intro c b
  let x₀ := -((b:ℝ)⁻¹ • c)
  let read := fun z : CriticalEmbedding.E n ↦ x₀+(b:ℝ)⁻¹ • z
  let χ := fun z ↦ f (read z)
  have smooth : ContDiff ℝ ∞ read := contDiff_const.add (contDiff_id.const_smul _)
  have radial (z : CriticalEmbedding.E n) : dist (read z) 0 = dist z c / (b:ℝ) := by
    have eq : read z = (b:ℝ)⁻¹ • (z-c) := by
      dsimp only [read,x₀]
      rw [smul_sub]
      abel
    rw [dist_zero_right,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos b.property,
      inv_mul_eq_div,← dist_eq_norm]
  have closed : tsupport χ ⊆ read ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage smooth.continuous)
    intro z hz
    change read z ∈ tsupport f
    exact subset_tsupport f hz
  have placed : tsupport χ ⊆ Metric.ball c (materialGridRadius n b) := by
    intro z hz
    have active : read z ∈ tsupport f := closed hz
    have withinBall : dist (read z) 0 < r+1 := Metric.mem_ball.mp (supp active)
    rw [radial] at withinBall
    exact Metric.mem_ball.mpr ((div_lt_iff₀ b.property).mp withinBall)
  have compact : IsCompact (tsupport χ) :=
    (isCompact_closedBall c (materialGridRadius n b)).of_isClosed_subset
      (isClosed_tsupport χ) (fun _ hz ↦ Metric.mem_closedBall.mpr (Metric.mem_ball.mp (placed hz)).le)
  refine ⟨χ,reg.comp smooth,compact,placed,?_,paid x₀ b⟩
  intro z hz
  have core : read z ∈ Metric.closedBall (0 : CriticalEmbedding.E n) r := by
    apply Metric.mem_closedBall.mpr
    rw [radial]
    exact (div_le_iff₀ b.property).mpr (Metric.mem_closedBall.mp hz)
  exact (flat.eventuallyEq_of_mem (op.mem_nhds (sub core))).comp_tendsto
    (smooth.continuous.continuousAt : ContinuousAt read z)

/-- A single price for all physical grid cells. The closed support of the
physical source lies in the inner ball, including boundary grid points. -/
theorem exists_registered_native_plateau_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ {κ : Type*} {M : Type*} {L : Type*}
      [DecidableEq κ] [Fintype L] [DecidableEq L]
      [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
      [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M]
      (site : MixedPhysicalSite κ L n M) (origins : L → CriticalEmbedding.E n)
      (b : Pos) (o : L) (idx : Fin n → ℤ),
      ∃ χ : CriticalEmbedding.E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Metric.ball (nativeGridCenter (origins o) b idx) (materialGridRadius n b) ∧
        (∀ z ∈ physicalGridSourceBody site.atlas site.center site.scale origins b o idx,
          χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧ ForcingJet N b univ univ χ C := by
  obtain ⟨C,model⟩ := exists_registered_ball_plateau_prices n N
  refine ⟨C,?_⟩
  intro κ M L _ _ _ _ _ _ _ _ site origins b o idx
  let c := nativeGridCenter (origins o) b idx
  obtain ⟨χ,smooth,cc,placed,flat,jet⟩ := model c b
  refine ⟨χ,smooth,cc,placed,?_,jet⟩
  intro z hz
  let v := z-c
  have each (k : Fin n) : (v k)^2 ≤ (b:ℝ)^2 := by
    have bound := physicalGridSourceBody_coordinate site origins b o idx hz k
    exact sq_le_sq.mpr (by rw [abs_of_pos b.property]; exact bound.trans (by linarith only [b.property.le]))
  have sum : ‖v‖^2 ≤ (n:ℝ)*(b:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  apply flat z
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) b.property.le)).mp
  simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum

#print axioms exists_registered_ball_plateau_prices

theorem exists_registered_double_plateau_prices (n N : ℕ) :
    ∃ C : ℝ≥0, ∀ (c : CriticalEmbedding.E n) (b : Pos),
      ∃ χ : CriticalEmbedding.E n → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ Metric.ball c (2*(b:ℝ)) ∧
        (∀ z ∈ Metric.closedBall c ((7/4:ℝ)*(b:ℝ)), χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
        ForcingJet N b univ univ χ C := by
  let r := (7/4:ℝ)
  have inside : Metric.closedBall (0 : CriticalEmbedding.E n) r ⊆ Metric.ball 0 ((2:ℝ)) := by
    intro z hz
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by unfold r; norm_num))
  obtain ⟨f,V,reg,cc,supp,_,op,sub,flat⟩ :=
    Smoothing.exists_buffer_cutoff (isCompact_closedBall (0 : CriticalEmbedding.E n) r)
      Metric.isOpen_ball inside
  obtain ⟨C,paid⟩ := registered_plateau_rescaling N f reg cc
  refine ⟨C,?_⟩
  intro c b
  let x₀ := -((b:ℝ)⁻¹ • c)
  let read := fun z : CriticalEmbedding.E n ↦ x₀+(b:ℝ)⁻¹ • z
  let χ := fun z ↦ f (read z)
  have smooth : ContDiff ℝ ∞ read := contDiff_const.add (contDiff_id.const_smul _)
  have radial (z : CriticalEmbedding.E n) : dist (read z) 0 = dist z c / (b:ℝ) := by
    have eq : read z = (b:ℝ)⁻¹ • (z-c) := by
      dsimp only [read,x₀]
      rw [smul_sub]
      abel
    rw [dist_zero_right,eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos b.property,
      inv_mul_eq_div,← dist_eq_norm]
  have closed : tsupport χ ⊆ read ⁻¹' tsupport f := by
    refine closure_minimal ?_ ((isClosed_tsupport f).preimage smooth.continuous)
    intro z hz
    change read z ∈ tsupport f
    exact subset_tsupport f hz
  have placed : tsupport χ ⊆ Metric.ball c (2*(b:ℝ)) := by
    intro z hz
    have active : read z ∈ tsupport f := closed hz
    have withinBall : dist (read z) 0 < (2:ℝ) := Metric.mem_ball.mp (supp active)
    rw [radial] at withinBall
    exact Metric.mem_ball.mpr ((div_lt_iff₀ b.property).mp withinBall)
  have compact : IsCompact (tsupport χ) :=
    (isCompact_closedBall c (2*(b:ℝ))).of_isClosed_subset
      (isClosed_tsupport χ) (fun _ hz ↦ Metric.mem_closedBall.mpr (Metric.mem_ball.mp (placed hz)).le)
  refine ⟨χ,reg.comp smooth,compact,placed,?_,paid x₀ b⟩
  intro z hz
  have core : read z ∈ Metric.closedBall (0 : CriticalEmbedding.E n) r := by
    apply Metric.mem_closedBall.mpr
    rw [radial]
    exact (div_le_iff₀ b.property).mpr (Metric.mem_closedBall.mp hz)
  exact (flat.eventuallyEq_of_mem (op.mem_nhds (sub core))).comp_tendsto
    (smooth.continuous.continuousAt : ContinuousAt read z)

#print axioms exists_registered_double_plateau_prices
#print axioms exists_registered_native_plateau_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
