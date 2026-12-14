import CriticalEmbedding.Coefficients.NativeSquaredMaterialPartition
import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Uniform physical cutoffs and observer estimates on material charts. -/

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

section QuantitativePhysicalBumps

open CriticalEmbedding.Convergence.Smoothing

/-- The chart count is fixed before a material refinement. Each chart
contributes at most the model packing constant to any support overlap. -/
theorem uniform_material_chart_overlap {X₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
    {L₀ : Type*} [Fintype L₀] (ratio:ℝ) :
    ∃ K:ℕ,∀ {P₀:Type*} (I:Finset P₀) (owner:P₀→L₀) (points:P₀→X₀)
      (centers:L₀→X₀) (scale:ℝ),0 < scale →
      (∀ x∈I,∀ y∈I,x≠y → owner x=owner y→scale<dist (points x) (points y)) →
      (I.filter (fun i=>dist (points i) (centers (owner i))≤ratio*scale)).card≤K := by
  classical
  obtain ⟨K,_,packing⟩ := uniform_material_packing_price (X₀:=X₀) ratio
  refine ⟨Fintype.card L₀*K,?_⟩
  intro P₀ I owner points centers scale hs apart
  let active := I.filter (fun i=>dist (points i) (centers (owner i))≤ratio*scale)
  let labels := ↥active
  let fibre := fun l:L₀=>{i:labels // owner i.val=l}
  have fibrePrice (l:L₀) : Fintype.card (fibre l)≤K := by
    apply packing (fun i:fibre l=>points i.val.val) (centers l) scale hs
    · intro i
      have h := (Finset.mem_filter.mp i.val.property).2
      simpa only [i.property] using h
    · intro i j different
      have distinct : i.val.val≠j.val.val := by
        intro eqn
        exact different (Subtype.ext (Subtype.ext eqn))
      exact apart i.val.val (Finset.mem_filter.mp i.val.property).1
        j.val.val (Finset.mem_filter.mp j.val.property).1 distinct
        (i.property.trans j.property.symm)
  let code : labels→Σ l:L₀,fibre l := fun i=>⟨owner i.val,⟨i,rfl⟩⟩
  have injective : Injective code := by
    intro i j h
    exact congrArg (fun p:Σ l:L₀,fibre l=>p.2.val) h
  have bound : Fintype.card labels≤Fintype.card L₀*K := calc
    Fintype.card labels≤Fintype.card (Σ l:L₀,fibre l) :=
      Fintype.card_le_of_injective code injective
    _=∑ l:L₀,Fintype.card (fibre l) := Fintype.card_sigma
    _≤∑ _l:L₀,K := Finset.sum_le_sum (fun l _=>fibrePrice l)
    _=Fintype.card L₀*K := by simp
  simpa only [labels,Fintype.card_coe] using bound

/-- One fixed smooth profile is used at every material scale. Its inner
and outer radii are two and four in the rescaled model coordinates. -/
def materialBumpProfile : ContDiffBump (0:Model) :=
  ⟨2,4,by norm_num,by norm_num⟩

def materialScaledBump (center:Model) (scale:{s:ℝ // 0 < s}) (z:Model) : ℝ :=
  materialBumpProfile ((scale:ℝ)⁻¹ • (z-center))

theorem materialScaledBump_contDiff (center:Model) (scale:{s:ℝ // 0 < s}) :
    ContDiff ℝ ∞ (materialScaledBump center scale) :=
  materialBumpProfile.contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul (scale:ℝ)⁻¹)

theorem materialScaledBump_range (center:Model) (scale:{s:ℝ // 0 < s}) (z:Model) :
    materialScaledBump center scale z∈Icc (0:ℝ) 1 :=
  ⟨materialBumpProfile.nonneg,materialBumpProfile.le_one⟩

theorem materialScaledBump_one (center:Model) (scale:{s:ℝ // 0 < s}) {z:Model}
    (close:dist z center≤2*(scale:ℝ)) : materialScaledBump center scale z=1 := by
  apply materialBumpProfile.one_of_mem_closedBall
  change dist ((scale:ℝ)⁻¹ • (z-center)) 0≤2
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos scale.property,
    ←div_eq_inv_mul]
  exact (div_le_iff₀ scale.property).2 (by simpa only [dist_eq_norm] using close)

theorem materialScaledBump_support (center:Model) (scale:{s:ℝ // 0 < s}) :
    Function.support (materialScaledBump center scale)=Metric.ball center (4*(scale:ℝ)) := by
  ext z
  change (scale:ℝ)⁻¹ • (z-center)∈Function.support materialBumpProfile ↔
    z∈Metric.ball center (4*(scale:ℝ))
  rw [materialBumpProfile.support_eq]
  simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos scale.property]
  change (scale:ℝ)⁻¹*‖z-center‖<4 ↔ dist z center<4*(scale:ℝ)
  rw [←div_eq_inv_mul,div_lt_iff₀ scale.property,dist_eq_norm]

theorem materialScaledBump_tsupport (center:Model) (scale:{s:ℝ // 0 < s}) :
    tsupport (materialScaledBump center scale)=Metric.closedBall center (4*(scale:ℝ)) := by
  rw [tsupport,materialScaledBump_support,
    closure_ball center (mul_pos (by norm_num : (0:ℝ)<4) scale.property).ne']

/-- A single global profile price pays every translation and dilation
in the original material observation scale. -/
theorem materialScaledBump_prices (J:ℕ) :
    ∃ B>0,∀ center:Model,∀ scale:{s:ℝ // 0 < s},
      WeightedJetBound J scale (univ:Set Model) (materialScaledBump center scale) B := by
  classical
  have bounded (k:Fin (J+1)) : ∃ B:ℝ,0≤B ∧
      ∀ z:Model,‖iteratedFDeriv ℝ k.val (materialBumpProfile:Model→ℝ) z‖≤B := by
    let f := iteratedFDeriv ℝ k.val (materialBumpProfile:Model→ℝ)
    have smooth : Continuous f := (materialBumpProfile.contDiff : ContDiff ℝ ∞ (materialBumpProfile:Model→ℝ)).continuous_iteratedFDeriv (by simp)
    have compact : HasCompactSupport f := materialBumpProfile.hasCompactSupport.iteratedFDeriv (𝕜:=ℝ) k.val
    obtain ⟨B,price⟩ := (compact.isCompact_range smooth).bddAbove_image continuous_norm.continuousOn
    exact ⟨max B 0,le_max_right _ _,fun z=>(price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
  choose bound nonneg paid using bounded
  let B := (∑ k:Fin (J+1),bound k)+1
  have positive : 0<B := by
    have h : 0 ≤ ∑ k:Fin (J+1),bound k := Finset.sum_nonneg (fun k _ => nonneg k)
    dsimp only [B]
    linarith
  refine ⟨B,positive,?_⟩
  intro center scale
  refine ⟨positive.le,?_⟩
  intro k hk z _
  let u := (scale:ℝ)⁻¹ • (z-center)
  have rescaled : (fun t:Model=>materialScaledBump center scale (z+(scale:ℝ) • t))=
      (fun t:Model=>materialBumpProfile (u+t)) := by
    funext t
    apply congrArg (materialBumpProfile:Model→ℝ)
    change (scale:ℝ)⁻¹ • (z+(scale:ℝ) • t-center)=u+t
    rw [show z+(scale:ℝ) • t-center=(z-center)+(scale:ℝ) • t by abel,
      smul_add,smul_smul,inv_mul_cancel₀ scale.property.ne',one_smul]
  have translate : ‖iteratedFDeriv ℝ k (fun t:Model=>materialBumpProfile (u+t)) 0‖=
      ‖iteratedFDeriv ℝ k (materialBumpProfile:Model→ℝ) u‖ := by
    simpa only [one_smul,one_pow,one_mul] using
      norm_material_dilated_jet (materialBumpProfile:Model→ℝ) u ⟨1,one_pos⟩ k
  rw [←norm_material_dilated_jet (materialScaledBump center scale) z scale k,rescaled,translate]
  let index:Fin (J+1):=⟨k,Nat.lt_succ_of_le hk⟩
  exact (paid index u).trans ((Finset.single_le_sum (fun l _=>nonneg l)
    (Finset.mem_univ index)).trans (by dsimp only [B]; linarith))

/-- Push one fixed profile through its original chart and extend it by
zero. The closed outer ball will be required to lie inside that chart. -/
def materialPhysicalBump (chart:OpenPartialHomeomorph M Model) (center:Model)
    (scale:{s:ℝ // 0 < s}) : M→ℝ :=
  chart.source.indicator (materialScaledBump center scale ∘ (chart:M→Model))

theorem materialPhysicalBump_tsupport
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0 < s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    tsupport (materialPhysicalBump chart center scale)⊆
      chart.symm '' Metric.closedBall center (4*(scale:ℝ)) := by
  have compact : IsCompact (chart.symm '' Metric.closedBall center (4*(scale:ℝ))) :=
    (isCompact_closedBall center (4*(scale:ℝ))).image_of_continuousOn
      (chart.symm.continuousOn.mono buffer)
  apply closure_minimal _ compact.isClosed
  intro x hx
  have src : x∈chart.source := by
    by_contra off
    exact hx (indicator_of_notMem off _)
  have live : materialScaledBump center scale (chart x)≠0 := by
    simpa only [Function.mem_support,materialPhysicalBump,indicator_of_mem src,Function.comp_apply] using hx
  have inside : chart x∈Metric.closedBall center (4*(scale:ℝ)) := by
    rw [←materialScaledBump_tsupport]
    exact subset_tsupport _ live
  exact ⟨chart x,inside,chart.left_inv src⟩

theorem materialPhysicalBump_contMDiff
    (chart:OpenPartialHomeomorph M Model) (maximal:chart∈IsManifold.maximalAtlas IM ∞ M)
    (center:Model) (scale:{s:ℝ // 0 < s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    ContMDiff IM 𝓘(ℝ,ℝ) ∞ (materialPhysicalBump chart center scale) := by
  apply contMDiff_of_tsupport
  intro x hx
  obtain ⟨z,hz,rfl⟩ := materialPhysicalBump_tsupport chart center scale buffer hx
  have src := chart.map_target (buffer hz)
  have regular := (materialScaledBump_contDiff center scale).contDiffAt.contMDiffAt.comp
    (chart.symm z) (contMDiffAt_of_mem_maximalAtlas maximal src)
  apply regular.congr_of_eventuallyEq
  filter_upwards [chart.open_source.mem_nhds src] with y hy
  exact indicator_of_mem hy _

theorem materialPhysicalBump_range
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0 < s}) (x:M) :
    materialPhysicalBump chart center scale x∈Icc (0:ℝ) 1 := by
  by_cases src:x∈chart.source
  · simpa only [Function.mem_support,materialPhysicalBump,indicator_of_mem src,Function.comp_apply] using
      materialScaledBump_range center scale (chart x)
  · simp only [materialPhysicalBump,indicator_of_notMem src]
    exact ⟨le_rfl,zero_le_one⟩

theorem materialPhysicalBump_one
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0 < s}) {x:M}
    (src:x∈chart.source) (close:dist (chart x) center≤2*(scale:ℝ)) :
    materialPhysicalBump chart center scale x=1 := by
  rw [materialPhysicalBump,indicator_of_mem src]
  exact materialScaledBump_one center scale close

theorem materialPhysicalBump_chart
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0 < s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) :
    materialChartPart chart (materialPhysicalBump chart center scale)=materialScaledBump center scale := by
  funext z
  by_cases hz:z∈chart.target
  · rw [materialChartPart_on_target chart _ hz]
    simp only [Function.comp_apply,materialPhysicalBump,indicator_of_mem (chart.map_target hz),
      chart.right_inv hz]
  · rw [materialChartPart,indicator_of_notMem hz]
    symm
    apply image_eq_zero_of_notMem_tsupport
    intro live
    rw [materialScaledBump_tsupport] at live
    exact hz (buffer live)


theorem materialPhysicalBump_support_read
    (chart:OpenPartialHomeomorph M Model) (center:Model) (scale:{s:ℝ // 0 < s})
    (buffer:Metric.closedBall center (4*(scale:ℝ))⊆chart.target) {x:M}
    (live:x∈tsupport (materialPhysicalBump chart center scale)) :
    x∈chart.source ∧ dist (chart x) center≤4*(scale:ℝ) := by
  obtain ⟨z,hz,rfl⟩ := materialPhysicalBump_tsupport chart center scale buffer live
  exact ⟨chart.map_target (buffer hz),by
    rw [chart.right_inv (buffer hz)]
    exact Metric.mem_closedBall.mp hz⟩

/-- This selects the physical bumps and their square-amplitude base
once. The overlap constant precedes the charts, source centers, scale
and finite selection. Every support remains in the originally named
chart and in the radius-eight source ball. -/
theorem exists_quantitative_material_partition {L₀:Type*} [Fintype L₀] :
    ∃ K:ℕ,∀ (charts:L₀→OpenPartialHomeomorph M Model),
      (∀ l,charts l∈IsManifold.maximalAtlas IM ∞ M) →
      ∀ (owner:M→L₀) (point:M→Model),
      (∀ x,point x∈(charts (owner x)).target) →
      (∀ x,(charts (owner x)).symm (point x)=x) →
      ∀ scale:{s:ℝ // 0 < s},
      (∀ x,Metric.closedBall (point x) (4*(scale:ℝ))⊆(charts (owner x)).target) →
      ∃ (I:Finset M) (P:SmoothPartitionOfUnity ↥I IM M (univ:Set M)),
        let bump:=fun i:↥I=>materialPhysicalBump (charts (owner i.val)) (point i.val) scale
        (∀ p:M,∃ x∈I,p∈(charts (owner x)).source ∧
          dist ((charts (owner x)) p) (point x)<2*(scale:ℝ)) ∧
        P.IsSubordinate (fun i=>(charts (owner i.val)).source ∩
          (charts (owner i.val)) ⁻¹' Metric.ball (point i.val) (8*(scale:ℝ))) ∧
        (∀ i,tsupport (P i:M→ℝ)=tsupport (bump i)) ∧
        (∀ p:M,(Finset.univ.filter (fun i:↥I=>p∈tsupport (bump i))).card≤K) ∧
        (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (bump i) ∧
          materialChartPart (charts (owner i.val)) (bump i)=materialScaledBump (point i.val) scale) ∧
        ∀ i p,materialSquareAmplitude P i p=
          bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹ := by
  classical
  obtain ⟨K,packing⟩ := uniform_material_chart_overlap (X₀:=Model) (L₀:=L₀) 4
  refine ⟨K,?_⟩
  intro charts maximal owner point target material scale buffer
  obtain ⟨I,apart,cover⟩ := finite_separated_material_cover
    charts owner point target material scale scale.property
  let bump:=fun i:↥I=>materialPhysicalBump (charts (owner i.val)) (point i.val) scale
  have smooth (i:↥I) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (bump i) :=
    materialPhysicalBump_contMDiff _ (maximal _) _ _ (buffer i.val)
  have nonneg (i:↥I) (p:M) : 0≤bump i p :=
    (materialPhysicalBump_range _ _ _ p).1
  have covered (p:M) : ∃ i:↥I,bump i p=1 := by
    obtain ⟨x,hx,src,«near»⟩ := cover p
    exact ⟨⟨x,hx⟩,materialPhysicalBump_one _ _ _ src «near».le⟩
  let P:=normalizedMaterialPartition bump smooth nonneg covered
  have support (i:↥I) : tsupport (P i:M→ℝ)=tsupport (bump i) :=
    normalizedMaterialPartition_tsupport bump smooth nonneg covered i
  refine ⟨I,P,cover,?_,support,?_,?_,?_⟩
  · intro i x live
    rw [support i] at live
    obtain ⟨src,«near»⟩ := materialPhysicalBump_support_read _ _ _ (buffer i.val) live
    refine ⟨src,Metric.mem_ball.mpr ?_⟩
    linarith only [«near»,scale.property]
  · intro p
    let «near»:=I.filter (fun x=>dist (point x) ((charts (owner x)) p)≤4*(scale:ℝ))
    let live:=Finset.univ.filter (fun i:↥I=>p∈tsupport (bump i))
    have localPrice : «near».card≤K :=
      packing I owner point (fun l=>(charts l) p) scale scale.property apart
    let code : ↥live→↥«near» := fun i=>
      ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,by
        have h := (materialPhysicalBump_support_read _ _ _ (buffer i.val.val)
          (Finset.mem_filter.mp i.property).2).2
        simpa only [dist_comm] using h⟩⟩
    have injective : Injective code := by
      intro i j eqn
      have eqval := congrArg (fun a : ↥«near» => a.val) eqn
      exact Subtype.ext (Subtype.ext eqval)
    have card : live.card≤«near».card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective code injective
    exact card.trans localPrice
  · intro i
    exact ⟨smooth i,materialPhysicalBump_chart _ _ _ (buffer i.val)⟩
  · exact normalizedMaterialPartition_amplitude bump smooth nonneg covered


/-- The value of the rescaled transition is bounded only on the actual
bump support. Positive derivatives use the original transition price;
the late translation is absent from those orders. -/
theorem scaled_material_transition_host_price
    (transition:Model→Model) {Ω:Set Model} (opened:IsOpen Ω)
    (smooth:ContDiffOn ℝ ∞ transition Ω) (center:Model)
    (scale:{s:ℝ // 0 < s}) (small:(scale:ℝ)≤1) (J:ℕ) {A:ℝ} (one:1≤A)
    (z:Model) (hz:z∈Ω) (close:dist (transition z) center≤4*(scale:ℝ))
    (positive:∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k transition z‖≤A^k) :
    WeightedJetBound J scale ({z}:Set Model)
      (fun y=>(scale:ℝ)⁻¹ • (transition y-center)) (max 4 (A^J)) := by
  refine ⟨(by norm_num : (0:ℝ)≤4).trans (le_max_left _ _),?_⟩
  intro k hk y hy
  have same : y=z := mem_singleton_iff.mp hy
  subst y
  rcases Nat.eq_zero_or_pos k with zero|pos
  · subst k
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,norm_smul,Real.norm_eq_abs,
      abs_inv,abs_of_pos scale.property,←div_eq_inv_mul]
    exact ((div_le_iff₀ scale.property).2 (by simpa only [dist_eq_norm] using close)).trans
      (le_max_left _ _)
  · have regular : ContDiffAt ℝ k transition z :=
      (smooth.contDiffAt (opened.mem_nhds hz)).of_le (by simp)
    have subtract : ContDiffAt ℝ k (fun y=>transition y-center) z :=
      regular.sub contDiffAt_const
    rw [iteratedFDeriv_const_smul_apply' subtract,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos scale.property]
    have derivative : iteratedFDeriv ℝ k (fun y=>transition y-center) z=
        iteratedFDeriv ℝ k transition z := by
      rw [show (fun y=>transition y-center)=transition-(fun _=>center) from rfl,
        iteratedFDeriv_sub_apply regular contDiffAt_const,
        iteratedFDeriv_const_of_ne (Nat.ne_of_gt pos),Pi.zero_apply,sub_zero]
    rw [derivative]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    have scaled : (scale:ℝ)^(q+1)*((scale:ℝ)⁻¹*‖iteratedFDeriv ℝ (q+1) transition z‖)=
        (scale:ℝ)^q*‖iteratedFDeriv ℝ (q+1) transition z‖ := by
      rw [pow_succ]
      field_simp [scale.property.ne']
    rw [scaled]
    calc
      (scale:ℝ)^q*‖iteratedFDeriv ℝ (q+1) transition z‖≤
          ‖iteratedFDeriv ℝ (q+1) transition z‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (pow_le_one₀ scale.property.le small (n:=q)) (norm_nonneg _)
      _≤A^(q+1) := positive _ (Nat.succ_le_iff.mpr (Nat.succ_pos q)) hk
      _≤A^J := pow_le_pow_right₀ one hk
      _≤max 4 (A^J) := le_max_right _ _

/-- On an observing chart, a support point comes from the same physical
closed support. Local vanishing is pulled back through the actual
inverse chart, including every derivative order. -/
theorem material_observer_tsupport (observer:OpenPartialHomeomorph M Model)
    (field:M→ℝ) {z:Model} (target:z∈observer.target)
    (live:z∈tsupport (field ∘ (observer.symm:Model→M))) :
    observer.symm z∈tsupport field := by
  by_contra off
  have zero := notMem_tsupport_iff_eventuallyEq.mp off
  have «near» : (field ∘ (observer.symm:Model→M))=ᶠ[𝓝 z] 0 := by
    have pulled := (observer.symm.continuousOn.continuousAt
      (observer.open_target.mem_nhds target)).tendsto.eventually zero
    exact pulled
  exact (notMem_tsupport_iff_eventuallyEq.mpr «near») live

/-- The primitive bump price is uniform on every observing chart with
the paid positive-order transition bound. Its value is paid by actual
support membership, never by a bound on arbitrary native origins. -/
theorem materialPhysicalBump_observer_prices (J:ℕ) (A:ℝ) (one:1≤A) :
    ∃ B>0,∀ (chart observer:OpenPartialHomeomorph M Model),
      chart∈IsManifold.maximalAtlas IM ∞ M →
      observer∈IsManifold.maximalAtlas IM ∞ M →
      ∀ (center:Model) (scale:{s:ℝ // 0 < s}),(scale:ℝ)≤1 →
      (Metric.closedBall center (4*(scale:ℝ))⊆chart.target) →
      ∀ Z:Set Model,Z⊆observer.target →
      (∀ z∈Z,observer.symm z∈tsupport (materialPhysicalBump chart center scale) →
        ∀ k,1≤k→k≤J→‖iteratedFDeriv ℝ k ((chart:M→Model) ∘ observer.symm) z‖≤A^k) →
      WeightedJetBound J scale Z
        ((materialPhysicalBump chart center scale) ∘ (observer.symm:Model→M)) B := by
  obtain ⟨profileFee,hfee,profilePrices⟩ := materialScaledBump_prices (n:=n) J
  have profileBound (z:Model) (k:ℕ) (hk:k≤J) :
      ‖iteratedFDeriv ℝ k (materialBumpProfile:Model→ℝ) z‖≤profileFee := by
    have hfun : materialScaledBump (0:Model) ⟨1,one_pos⟩ = (materialBumpProfile:Model→ℝ) := by
      funext y
      simp [materialScaledBump]
    simpa only [hfun,one_pow,one_mul] using
      (profilePrices 0 ⟨1,one_pos⟩).2 k hk z (mem_univ z)
  let B := (J.factorial:ℝ)*profileFee*(1+((J:ℝ)+1)*max 4 (A^J))^J
  have positive : 0<B := by
    have four : (0:ℝ)<max 4 (A^J) := (by norm_num : (0:ℝ)<4).trans_le (le_max_left _ _)
    dsimp only [B]
    positivity
  refine ⟨B,positive,?_⟩
  intro chart observer chartMax observerMax center scale small buffer Z inside transitionPrice
  let primitive:=materialPhysicalBump chart center scale
  let field:=primitive ∘ (observer.symm:Model→M)
  refine ⟨positive.le,?_⟩
  intro k hk z hz
  by_cases live:observer.symm z∈tsupport primitive
  · have own:observer.symm z∈chart.source :=
      (materialPhysicalBump_support_read chart center scale buffer live).1
    let Ω:=observer.target∩observer.symm ⁻¹' chart.source
    have opened:IsOpen Ω:=observer.isOpen_inter_preimage_symm chart.open_source
    have atZ:z∈Ω:=⟨inside hz,own⟩
    let transition:Model→Model:=(chart:M→Model) ∘ observer.symm
    have smooth:ContDiffOn ℝ ∞ transition Ω:=maximalTransition_contDiffOn chartMax observerMax
    let host:=fun y:Model=>(scale:ℝ)⁻¹ • (transition y-center)
    have hostSmooth:ContDiffOn ℝ ∞ host Ω:=(smooth.sub contDiffOn_const).const_smul _
    have hostPrice:=scaled_material_transition_host_price transition opened smooth center scale
      small J one z atZ (materialPhysicalBump_support_read chart center scale buffer live).2
      (transitionPrice z hz live)
    have same:field=ᶠ[𝓝 z] (materialBumpProfile ∘ host) := by
      filter_upwards [opened.mem_nhds atZ] with y hy
      exact indicator_of_mem (show observer.symm y ∈ chart.source from hy.2) (materialScaledBump center scale ∘ (chart:M→Model))
    have jet:iteratedFDeriv ℝ k field z=
        iteratedFDeriv ℝ k (materialBumpProfile ∘ host) z :=
      (same.iteratedFDeriv ℝ k).eq_of_nhds
    rw [jet]
    exact weighted_spatial_operator_comp_price host (materialBumpProfile:Model→ℝ)
      opened isOpen_univ hostSmooth materialBumpProfile.contDiff.contDiffOn z atZ
      (by simp) (mem_univ _) scale J (max 4 (A^J)) profileFee hostPrice
      (fun l hl=>profileBound _ l hl) k hk
  · have zero:=notMem_tsupport_iff_eventuallyEq.mp live
    have «near»:field=ᶠ[𝓝 z] 0 := by
      have pulled := (observer.symm.continuousOn.continuousAt
        (observer.open_target.mem_nhds (inside hz))).tendsto.eventually zero
      exact pulled
    have jet:iteratedFDeriv ℝ k field z=0 := by
      simpa only [iteratedFDeriv_zero,Pi.zero_apply] using
        («near».iteratedFDeriv ℝ k).eq_of_nhds
    rw [jet,norm_zero,mul_zero]
    exact positive.le


/-- The actual normalised amplitudes inherit one early observing-chart
price. The input partition is the one constructed from these very
bumps; its pointwise identity is used as an equality of full functions. -/
theorem quantitative_material_amplitude_observer_prices (J K:ℕ) (A:ℝ) (one:1≤A) :
    ∃ C>0,∀ {κ:Type*} [Fintype κ]
      (charts:κ→OpenPartialHomeomorph M Model),
      (∀ i,charts i∈IsManifold.maximalAtlas IM ∞ M) →
      ∀ (centers:κ→Model) (scale:{s:ℝ // 0 < s}),(scale:ℝ)≤1 →
      (∀ i,Metric.closedBall (centers i) (4*(scale:ℝ))⊆(charts i).target) →
      let bump:=fun i=>materialPhysicalBump (charts i) (centers i) scale
      (∀ p:M,∃ i,bump i p=1) →
      (∀ p:M,(Finset.univ.filter (fun i:κ=>p∈tsupport (bump i))).card≤K) →
      ∀ P:SmoothPartitionOfUnity κ IM M (univ:Set M),
      (∀ i p,materialSquareAmplitude P i p=bump i p*(Real.sqrt (∑ j,(bump j p)^2))⁻¹) →
      ∀ observer:OpenPartialHomeomorph M Model,
      observer∈IsManifold.maximalAtlas IM ∞ M →
      ∀ Z:Set Model,Z⊆observer.target →
      (∀ i z,z∈Z → observer.symm z∈tsupport (bump i)→∀ k,1≤k→k≤J→
        ‖iteratedFDeriv ℝ k ((charts i:M→Model) ∘ observer.symm) z‖≤A^k) →
      ∀ i,WeightedJetBound J scale Z
        ((materialSquareAmplitude P i) ∘ (observer.symm:Model→M)) C := by
  classical
  obtain ⟨bumpFee,hbump,bumpPrices⟩ := materialPhysicalBump_observer_prices (n:=n) (M:=M) J A one
  obtain ⟨C,hC,normalise⟩ := normalized_material_amplitude_price J K bumpFee hbump.le
  refine ⟨C,hC,?_⟩
  intro κ _ charts maximal centers scale small buffer bump covered overlap P same
    observer observerMax Z inside transition i
  let localBump:=fun j:κ=>(bump j) ∘ (observer.symm:Model→M)
  have smooth (j:κ) : ContDiffOn ℝ ∞ (localBump j) observer.target := by
    intro z hz
    have regular:=materialPhysicalBump_contMDiff (charts j) (maximal j) (centers j) scale (buffer j)
    exact ((regular (observer.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas observerMax hz)).contDiffAt.contDiffWithinAt
  have localOverlap (z:Model) (hz:z∈Z) :
      (Finset.univ.filter (fun j:κ=>z∈tsupport (localBump j))).card≤K := by
    have subset : Finset.univ.filter (fun j:κ=>z∈tsupport (localBump j))⊆
        Finset.univ.filter (fun j:κ=>observer.symm z∈tsupport (bump j)) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        material_observer_tsupport observer (bump j) (inside hz) (Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card subset).trans (overlap (observer.symm z))
  have each (j:κ) : WeightedJetBound J scale Z (localBump j) bumpFee :=
    bumpPrices (charts j) observer (maximal j) observerMax (centers j) scale small
      (buffer j) Z inside (fun z hz live k positive enough=>transition j z hz live k positive enough)
  have actual : ((materialSquareAmplitude P i) ∘ (observer.symm:Model→M))=
      (fun z=>localBump i z*(Real.sqrt (∑ j,(localBump j z)^2))⁻¹) := by
    funext z
    exact same i (observer.symm z)
  rw [actual]
  exact normalise localBump observer.target Z observer.open_target smooth inside
    (fun z _=>covered (observer.symm z))
    (fun j z _=>materialPhysicalBump_range (charts j) (centers j) scale (observer.symm z))
    localOverlap scale each i


end QuantitativePhysicalBumps


#print axioms exists_quantitative_material_partition
#print axioms materialPhysicalBump_observer_prices
#print axioms quantitative_material_amplitude_observer_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
