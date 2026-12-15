import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps

/-! A finite atlas of the original measured centers, not a replacement of the
underlying mixed site. The overlap and weighted derivative fee are chosen
before the scale, centers and attached normal data. -/

noncomputable section
open Set Function Filter Manifold CriticalEmbedding.Installation
open scoped Classical BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

open CriticalEmbedding.Convergence.Smoothing
local notation "Pos" => {a : ℝ // 0 < a}

/-- The extension by zero is paid globally. Charges near the edge are local
charges in the old chart; outside the support even the derivative vanishes. -/
private theorem registered_cut_of_amplitude
    {κ : Type*} [Fintype κ] (p : SmoothPartitionOfUnity κ IM M (univ : Set M))
    (i : κ) (e : OpenPartialHomeomorph M Model)
    (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (center : Model) (u : Pos) (J : ℕ) (C : ℝ)
    (buf : Metric.closedBall center (4*(u:ℝ)) ⊆ e.target)
    (body : tsupport (p i : M → ℝ) ⊆ e.source ∩ e ⁻¹' Metric.closedBall center (4*(u:ℝ)))
    (price : WeightedJetBound J u (Metric.closedBall center (4*(u:ℝ)))
      ((materialSquareAmplitude p i) ∘ (e.symm:Model→M)) C) :
    let q := materialSquarePartition p
    let cut := materialChartPart e (q i)
    (∀ z, cut z ≠ 0 → z ∈ Metric.closedBall center (4*(u:ℝ))) ∧
    tsupport (q i : M → ℝ) ⊆ e.source ∩ e ⁻¹' Metric.closedBall center (4*(u:ℝ)) ∧
    EqOn cut ((q i : M→ℝ) ∘ (e.symm:Model→M)) e.target ∧
    ContDiff ℝ ∞ cut ∧ WeightedJetBound J u univ cut (2^J*C*C) ∧
    ∀ z, cut z ∈ Icc (0:ℝ) 1 := by
  intro q cut
  have body' : tsupport (q i : M → ℝ) ⊆ e.source ∩ e ⁻¹' Metric.closedBall center (4*(u:ℝ)) := by
    rw [show tsupport (q i : M → ℝ) = tsupport (p i : M → ℝ) from
      materialSquarePartition_tsupport p i]
    exact body
  have inside := body'.trans inter_subset_left
  have live : tsupport cut ⊆ Metric.closedBall center (4*(u:ℝ)) := by
    rw [show tsupport cut = e '' tsupport (q i : M → ℝ) from materialChartPart_tsupport e (q i) inside]
    rintro _ ⟨x,hx,rfl⟩
    exact (body' hx).2
  have same := materialChartPart_on_target e (q i)
  refine ⟨fun z hz => live (subset_tsupport _ hz),body',same,
    (materialChartPart_regular e he (q i) (q i).contMDiff inside).1,?_,?_⟩
  · let amp := materialChartPart e (materialSquareAmplitude p i)
    have ampBody : tsupport (materialSquareAmplitude p i) ⊆ e.source := by
      rw [materialSquareAmplitude_tsupport]
      exact body.trans inter_subset_left
    have smooth : ContDiff ℝ ∞ amp :=
      (materialChartPart_regular e he _ (materialSquareAmplitude_contMDiff p i) ampBody).1
    have paid : WeightedJetBound J u (Metric.closedBall center (4*(u:ℝ))) amp C := by
      refine ⟨price.1,?_⟩
      intro k hk z hz
      have germ : amp =ᶠ[𝓝 z] ((materialSquareAmplitude p i) ∘ (e.symm:Model→M)) :=
        Filter.mem_of_superset (e.open_target.mem_nhds (buf hz))
          (fun _ ht => materialChartPart_on_target e (materialSquareAmplitude p i) ht)
      rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
      exact price.2 k hk z hz
    have bill := weighted_jet_scalar_product amp amp isOpen_univ smooth.contDiffOn
      smooth.contDiffOn (subset_univ _) u J paid paid
    have eqn : cut = fun z => amp z • amp z := by
      change materialChartPart e (materialSquarePartition p i) = _
      rw [materialSquarePartition_chart_square]
      funext z
      exact pow_two _
    refine ⟨bill.1,?_⟩
    intro k hk z _
    by_cases hz : z ∈ Metric.closedBall center (4*(u:ℝ))
    · rw [eqn]
      exact bill.2 k hk z hz
    · have off : z ∉ tsupport (iteratedFDeriv ℝ k cut) := fun h =>
        hz (live (tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=cut) k h))
      rw [image_eq_zero_of_notMem_tsupport off,norm_zero,mul_zero]
      exact bill.1
  · intro z
    by_cases hz : z ∈ e.target
    · rw [show cut z = q i (e.symm z) from same hz]
      exact ⟨q.nonneg i _,q.le_one i _⟩
    · rw [show cut z = 0 from indicator_of_notMem hz _]
      exact ⟨le_rfl,zero_le_one⟩

/-- All members of the finite family are chosen from the supplied, already
installed physical centers. The material points, owner, centers and all
attached data stay fixed when passing to the small indexing universe.
The overlap and cut tariff depend only on the transition book and order. -/
theorem registered_prepared_centers {L : Type*} [Fintype L] (J : ℕ) (A : ℝ) (one : 1 ≤ A) :
    ∃ overlap : ℕ, ∃ price : ℝ, 0 < price ∧
    ∀ (charts : L → OpenPartialHomeomorph M Model),
    (∀ i, charts i ∈ IsManifold.maximalAtlas IM ∞ M) →
    ∀ (region : L → Set Model), (∀ i, region i ⊆ (charts i).target) →
    (∀ i j z, z ∈ region i → (charts i).symm z ∈ (charts j).source →
      charts j ((charts i).symm z) ∈ region j → ∀ k, 1 ≤ k → k ≤ J →
      ‖iteratedFDeriv ℝ k ((charts j : M→Model) ∘ (charts i).symm) z‖ ≤ A^k) →
    ∀ (u : Pos), (u:ℝ) ≤ 1 → ∀ (data : M → L → Model → Prop),
    (∀ x, ∃ i y, (charts i).symm y = x ∧
      Metric.closedBall y (256*(u:ℝ)) ⊆ region i ∧ data x i y) →
    ∃ (Room : Type) (_ : Fintype Room)
      (who : Room → M) (owner : Room → L) (center : Room → Model)
      (mask : Room → M → ℝ) (cut : Room → Model → ℝ),
      (∀ x, ∑ i, mask i x = 1) ∧
      (∀ x, (Finset.univ.filter (fun i => x ∈ tsupport
        (materialPhysicalBump (charts (owner i)) (center i) u))).card ≤ overlap) ∧
      (∀ i z, cut i z ≠ 0 → z ∈ Metric.closedBall (center i) (4*(u:ℝ))) ∧
      ∀ i, (charts (owner i)).symm (center i) = who i ∧ data (who i) (owner i) (center i) ∧
        Metric.closedBall (center i) (256*(u:ℝ)) ⊆ region (owner i) ∧
        ContMDiff IM 𝓘(ℝ,ℝ) ∞ (mask i) ∧
        tsupport (mask i) ⊆ (charts (owner i)).source ∩
          (charts (owner i)) ⁻¹' Metric.closedBall (center i) (4*(u:ℝ)) ∧
        EqOn (cut i) (mask i ∘ ((charts (owner i)).symm : Model → M)) (charts (owner i)).target ∧
        ContDiff ℝ ∞ (cut i) ∧ WeightedJetBound J u univ (cut i) price ∧
        ∀ z, cut i z ∈ Icc (0:ℝ) 1 := by
  classical
  obtain ⟨overlap,partition⟩ := exists_quantitative_material_partition (n:=n) (M:=M) (L₀:=L)
  obtain ⟨C,hC,amplitudes⟩ :=
    quantitative_material_amplitude_observer_prices (n:=n) (M:=M) J overlap A one
  refine ⟨overlap,2^J*C*C,by positivity,?_⟩
  intro charts maximal region inside transition u unit data pieces
  choose owner center represented broad payload using pieces
  have hu := u.property
  have narrow (x : M) : Metric.closedBall (center x) (4*(u:ℝ)) ⊆ region (owner x) :=
    (Metric.closedBall_subset_closedBall (by linarith only [hu] : 4*(u:ℝ) ≤ 256*(u:ℝ))).trans (broad x)
  have target (x : M) := (narrow x).trans (inside (owner x))
  have hit (x : M) : center x ∈ (charts (owner x)).target :=
    target x (Metric.mem_closedBall_self (by positivity))
  obtain ⟨I,p,cover,_,support,bound,_,actual⟩ :=
    partition charts maximal owner center hit represented u target
  let e := fun i : ↥I => charts (owner i.val)
  let y := fun i : ↥I => center i.val
  let bump := fun i : ↥I => materialPhysicalBump (e i) (y i) u
  have covered (x : M) : ∃ i : ↥I, bump i x = 1 := by
    obtain ⟨a,ha,src,hclose⟩ := cover x
    exact ⟨⟨a,ha⟩,materialPhysicalBump_one _ _ u src hclose.le⟩
  have body (i : ↥I) :
      tsupport (p i : M → ℝ) ⊆ (e i).source ∩ (e i) ⁻¹' Metric.closedBall (y i) (4*(u:ℝ)) := by
    rw [support i]
    intro x hx
    obtain ⟨src,close⟩ := materialPhysicalBump_support_read (e i) (y i) u (target i.val) hx
    exact ⟨src,Metric.mem_closedBall.mpr close⟩
  have pay (i : ↥I) : WeightedJetBound J u (Metric.closedBall (y i) (4*(u:ℝ)))
      ((materialSquareAmplitude p i) ∘ ((e i).symm:Model→M)) C := by
    apply amplitudes e (fun j => maximal (owner j.val)) y u unit
      (fun j => target j.val) covered bound p actual (e i) (maximal (owner i.val))
      _ (target i.val) _ i
    intro j z hz live k positive enough
    obtain ⟨src,close⟩ := materialPhysicalBump_support_read (e j) (y j) u (target j.val) live
    exact transition (owner i.val) (owner j.val) z (narrow i.val hz) src
      (narrow j.val (Metric.mem_closedBall.mpr close)) k positive enough
  let q := materialSquarePartition p
  have each (i : ↥I) := registered_cut_of_amplitude p i (e i) (maximal (owner i.val))
    (y i) u J C (target i.val) (body i) (pay i)
  let idx : Fin (Fintype.card ↥I) ≃ ↥I := (Fintype.equivFin ↥I).symm
  refine ⟨Fin (Fintype.card ↥I),inferInstance,fun i => (idx i).val,fun i => owner (idx i).val,
    fun i => y (idx i),fun i => (q (idx i) : M → ℝ),fun i => materialChartPart (e (idx i)) (q (idx i)),
    ?_,?_,fun i => (each (idx i)).1,?_⟩
  · intro x
    refine (idx.sum_comp (fun i => q i x)).trans ?_
    simpa only [finsum_eq_sum_of_fintype] using q.sum_eq_one (Set.mem_univ x)
  · intro x
    refine le_trans ?_ (bound x)
    apply Finset.card_le_card_of_injOn idx
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · exact idx.injective.injOn
  · intro i
    exact ⟨represented (idx i).val,payload (idx i).val,broad (idx i).val,(q (idx i)).contMDiff,(each (idx i)).2⟩

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
