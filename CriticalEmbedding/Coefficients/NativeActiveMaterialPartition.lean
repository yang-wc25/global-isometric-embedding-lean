import CriticalEmbedding.Coefficients.NativeMaterialPackingBounds
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Active material windows, zero extensions and quantitative Euclidean partitions. -/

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
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

section MaterialPartitionCoordinates

/-- A physical weight read in its owning chart, extended by zero to the
entire Euclidean model. -/
def materialChartPart (e : OpenPartialHomeomorph M Model) (mask : M→ℝ) : Model→ℝ :=
  e.target.indicator (mask ∘ (e.symm:Model→M))

theorem materialChartPart_on_target (e : OpenPartialHomeomorph M Model) (mask : M→ℝ) :
    EqOn (materialChartPart e mask) (mask ∘ (e.symm:Model→M)) e.target := by
  intro z hz
  exact indicator_of_mem hz _

theorem materialChartPart_on_source (e : OpenPartialHomeomorph M Model) (mask : M→ℝ)
    {p : M} (hp : p∈e.source) : materialChartPart e mask (e p)=mask p := by
  have eqn := materialChartPart_on_target e mask (e.map_source hp)
  simpa only [Function.comp_apply,e.left_inv hp] using eqn

/-- Closed physical support lies wholly inside the chart, so its image
is compact and disjoint from every point of the model boundary. -/
theorem materialChartPart_tsupport (e : OpenPartialHomeomorph M Model) (mask : M→ℝ)
    (supported : tsupport mask⊆e.source) :
    tsupport (materialChartPart e mask)=e '' tsupport mask := by
  let part := materialChartPart e mask
  have compact : IsCompact (e '' tsupport mask) :=
    (isClosed_tsupport mask).isCompact.image_of_continuousOn (e.continuousOn.mono supported)
  have live : Function.support part⊆e '' tsupport mask := by
    intro z nz
    by_cases hz : z∈e.target
    · have eqn := materialChartPart_on_target e mask hz
      have hp : mask (e.symm z)≠0 := fun h => nz (eqn.trans h)
      exact ⟨e.symm z,subset_tsupport mask hp,e.right_inv hz⟩
    · exact (nz (indicator_of_notMem hz _)).elim
  refine le_antisymm (closure_minimal live compact.isClosed) ?_
  rintro _ ⟨p,hp,rfl⟩
  by_contra off
  have vanish : part=ᶠ[𝓝 (e p)] 0 := notMem_tsupport_iff_eventuallyEq.mp off
  have src := supported hp
  have «near» : ∀ᶠ q in 𝓝 p,part (e q)=0 :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds src)).tendsto.eventually vanish
  have localZero : mask=ᶠ[𝓝 p] 0 := by
    filter_upwards [e.open_source.mem_nhds src,«near»] with q hq hzero
    exact (materialChartPart_on_source e mask hq).symm.trans hzero
  exact (notMem_tsupport_iff_eventuallyEq.mpr localZero) hp

theorem materialChartPart_regular (e : OpenPartialHomeomorph M Model)
    (atlas : e∈IsManifold.maximalAtlas IM ∞ M) (mask : M→ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (supported : tsupport mask⊆e.source) :
    ContDiff ℝ ∞ (materialChartPart e mask) ∧ HasCompactSupport (materialChartPart e mask) := by
  have supportEq := materialChartPart_tsupport e mask supported
  have compact : IsCompact (e '' tsupport mask) :=
    (isClosed_tsupport mask).isCompact.image_of_continuousOn (e.continuousOn.mono supported)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro z
    by_cases hz : z∈e.target
    · have pull := ((smooth (e.symm z)).comp z (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt
      exact pull.congr_of_eventuallyEq (Filter.mem_of_superset (e.open_target.mem_nhds hz) (fun _ h => materialChartPart_on_target e mask h))
    · have off : z∉tsupport (materialChartPart e mask) := by
        rw [supportEq]
        rintro ⟨p,hp,rfl⟩
        exact hz (e.map_source (supported hp))
      have zero : ContDiffAt ℝ ∞ (fun _ : Model => (0:ℝ)) z := contDiffAt_const
      exact zero.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp off)
  · change IsCompact (tsupport (materialChartPart e mask))
    rwa [supportEq]

/-- The original half-ball support and full outer buffer imply all
smoothness and support obligations for an active Euclidean window. -/
theorem euclidean_material_part (e : OpenPartialHomeomorph M Model)
    (atlas : e∈IsManifold.maximalAtlas IM ∞ M) (mask : M→ℝ)
    (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask) (center : Model) (r : ℝ) (active : Set Model)
    (physical : tsupport mask⊆e.source ∩ e ⁻¹' Metric.ball center (r/2))
    (buffer : Metric.closedBall center r⊆e.target∩active) :
    let part := materialChartPart e mask
    ContDiff ℝ ∞ part ∧ HasCompactSupport part ∧
      tsupport part=e '' tsupport mask ∧ tsupport part⊆Metric.ball center (r/2) ∧
      tsupport part⊆active ∧ EqOn part (mask ∘ (e.symm:Model→M)) e.target ∧
      e.source.indicator (part ∘ (e:M→Model))=mask := by
  intro part
  have src : tsupport mask⊆e.source := fun _ h => (physical h).1
  obtain ⟨regular,compact⟩ := materialChartPart_regular e atlas mask smooth src
  have supportEq := materialChartPart_tsupport e mask src
  have inside : tsupport part⊆Metric.ball center (r/2) := by
    rw [show tsupport part=e '' tsupport mask from supportEq]
    rintro _ ⟨p,hp,rfl⟩
    exact (physical hp).2
  refine ⟨regular,compact,supportEq,inside,?_,materialChartPart_on_target e mask,?_⟩
  · intro z hz
    have h := Metric.mem_ball.mp (inside hz)
    have nn : 0≤dist z center := dist_nonneg
    exact (buffer (Metric.mem_closedBall.mpr (by linarith))).2
  · funext p
    by_cases hp : p∈e.source
    · rw [indicator_of_mem hp]
      exact materialChartPart_on_source e mask hp
    · rw [indicator_of_notMem hp]
      exact (image_eq_zero_of_notMem_tsupport (fun ht => hp (src ht))).symm


/-- The original finite partition in Euclidean coordinates. Extending the
owning-chart evaluations back by zero recovers the same partition at
every material point. All derivative orders up to any specified finite
order have one global bound, including outside the active windows. -/
theorem finite_euclidean_material_partition {κ : Type*} [Fintype κ]
    (P : SmoothPartitionOfUnity κ IM M (Set.univ:Set M))
    (e : κ→OpenPartialHomeomorph M Model) (atlas : ∀ i,e i∈IsManifold.maximalAtlas IM ∞ M)
    (center : κ→Model) (r : κ→ℝ) (active : κ→Set Model)
    (physical : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source ∩ (e i) ⁻¹' Metric.ball (center i) (r i/2))
    (buffer : ∀ i,Metric.closedBall (center i) (r i)⊆(e i).target ∩ active i) :
    let part := fun i => materialChartPart (e i) (P i)
    (∀ i,ContDiff ℝ ∞ (part i) ∧ HasCompactSupport (part i) ∧
      tsupport (part i)=e i '' tsupport (P i : M→ℝ) ∧ tsupport (part i)⊆active i ∧
      (∀ z,part i z∈Set.Icc (0:ℝ) 1) ∧
      (∀ z∈(e i).target,∀ k:ℕ,iteratedFDeriv ℝ k (part i) z=
        iteratedFDeriv ℝ k ((P i : M→ℝ) ∘ ((e i).symm:Model→M)) z) ∧
      ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k (part i))⊆active i) ∧
    (∀ p:M,∑ i,(e i).source.indicator ((part i) ∘ (e i:M→Model)) p=1) ∧
    ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (part i) z‖≤C := by
  classical
  intro part
  have each (i : κ) := euclidean_material_part (e i) (atlas i) (P i) (P i).contMDiff
    (center i) (r i) (active i) (physical i) (buffer i)
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨regular,compact,same,_,inside,read,_⟩ := each i
    refine ⟨regular,compact,same,inside,?_,?_,?_⟩
    · intro z
      by_cases hz : z∈(e i).target
      · rw [show part i z=P i ((e i).symm z) from read hz]
        exact ⟨P.nonneg i _,P.le_one i _⟩
      · have zero : part i z=0 := indicator_of_notMem hz _
        rw [zero]
        exact ⟨le_rfl,zero_le_one⟩
    · intro z hz k
      have germ : part i=ᶠ[𝓝 z] ((P i : M→ℝ) ∘ ((e i).symm:Model→M)) :=
        Filter.mem_of_superset ((e i).open_target.mem_nhds hz) (fun _ ht => read ht)
      exact (germ.iteratedFDeriv ℝ k).eq_of_nhds
    · intro k
      exact (tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=part i) k).trans inside
  · intro p
    have back (i : κ) : (e i).source.indicator ((part i) ∘ (e i:M→Model)) p=P i p :=
      congrFun (each i).2.2.2.2.2.2 p
    simpa only [back,finsum_eq_sum_of_fintype] using P.sum_eq_one (Set.mem_univ p)
  · intro J
    have bounded (i : κ) (k : Fin (J+1)) :
        ∃ B:ℝ, 0≤B ∧ ∀ z,‖iteratedFDeriv ℝ k.val (part i) z‖≤B := by
      let f := iteratedFDeriv ℝ k.val (part i)
      have regular : Continuous f := (each i).1.continuous_iteratedFDeriv (by simp)
      have compact : HasCompactSupport f := (each i).2.1.iteratedFDeriv (𝕜:=ℝ) k.val
      have image := compact.isCompact_range regular
      obtain ⟨bound,price⟩ := image.bddAbove_image continuous_norm.continuousOn
      exact ⟨max bound 0,le_max_right _ _,fun z => (price ⟨f z,⟨z,rfl⟩,rfl⟩).trans (le_max_left _ _)⟩
    choose B positive price using bounded
    let total := ∑ i,∑ k,B i k
    have nonneg (i : κ) : 0≤∑ k,B i k := Finset.sum_nonneg (fun k _ => positive i k)
    have htotal : 0≤total := Finset.sum_nonneg (fun i _ => nonneg i)
    refine ⟨total+1,by linarith,?_⟩
    intro i k hk z
    let k' : Fin (J+1) := ⟨k,Nat.lt_succ_of_le hk⟩
    have inner₁ : B i k'≤∑ l,B i l :=
      Finset.single_le_sum (fun l _ => positive i l) (Finset.mem_univ k')
    have outer₁ : (∑ l,B i l)≤total := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
    exact (price i k' z).trans (inner₁.trans (outer₁.trans (by linarith)))


/-- Reassembling the chart weights in an observing chart preserves
the normalized sum and its complete derivative in each order. The
local chart transition is used only where the owning chart contains
the material point. -/
theorem material_partition_observer_jets {κ : Type*} [Fintype κ]
    (P : SmoothPartitionOfUnity κ IM M (Set.univ:Set M))
    (e : κ→OpenPartialHomeomorph M Model)
    (supported : ∀ i,tsupport (P i : M→ℝ)⊆(e i).source)
    (obs : OpenPartialHomeomorph M Model) (atlas : obs∈IsManifold.maximalAtlas IM ∞ M) :
    let W := fun i z => (e i).source.indicator
      ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)
    (∀ i,W i=(P i : M→ℝ) ∘ (obs.symm:Model→M)) ∧
      (∀ z,∑ i,W i z=1) ∧
      (∀ i,ContDiffOn ℝ ∞ (W i) obs.target) ∧
      (∀ z∈obs.target,∀ k:ℕ,
        (∑ i,iteratedFDeriv ℝ k (W i) z)=iteratedFDeriv ℝ k (fun _ : Model => (1:ℝ)) z) ∧
      ∀ K : Set Model,IsCompact K → K⊆obs.target → ∀ J:ℕ,∃ B>0,
        ∀ z∈K,∀ i,∀ k≤J,‖iteratedFDeriv ℝ k (W i) z‖≤B := by
  classical
  intro W
  have back (i : κ) : W i=(P i : M→ℝ) ∘ (obs.symm:Model→M) := by
    funext z
    by_cases h : obs.symm z∈(e i).source
    · change (e i).source.indicator ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)=_
      rw [indicator_of_mem h]
      exact materialChartPart_on_source (e i) (P i) h
    · change (e i).source.indicator ((materialChartPart (e i) (P i)) ∘ (e i:M→Model)) (obs.symm z)=_
      rw [indicator_of_notMem h]
      exact (image_eq_zero_of_notMem_tsupport (fun hs => h (supported i hs))).symm
  have normalization (z : Model) : ∑ i,W i z=1 := by
    simp only [back,Function.comp_apply]
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (Set.mem_univ (obs.symm z))
  have smooth (i : κ) : ContDiffOn ℝ ∞ (W i) obs.target := by
    rw [back]
    intro z hz
    exact ((((P i).contMDiff (obs.symm z)).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hz)).contDiffAt).contDiffWithinAt
  refine ⟨back,normalization,smooth,?_,?_⟩
  · intro z hz k
    have derivatives (i : κ) (_ : i∈(Finset.univ:Finset κ)) : ContDiffAt ℝ k (W i) z :=
      ((smooth i).contDiffAt (obs.open_target.mem_nhds hz)).of_le (by simp)
    have identity : (fun p => ∑ i,W i p)=(fun _ : Model => (1:ℝ)) := funext normalization
    rw [←iteratedFDeriv_fun_sum_apply derivatives,identity]
  · intro K compact within J
    let charge (z : Model) := ∑ i,∑ k : Fin (J+1),‖iteratedFDeriv ℝ k.val (W i) z‖
    have continuous (i : κ) (k : Fin (J+1)) : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k.val (W i) z‖) K := by
      have hc := (smooth i).continuousOn_iteratedFDerivWithin (m:=k.val) (by simp)
        obs.open_target.uniqueDiffOn
      have eqn := iteratedFDerivWithin_of_isOpen (𝕜:=ℝ) (f:=W i) k.val obs.open_target
      have ordinary : ContinuousOn (iteratedFDeriv ℝ k.val (W i)) obs.target :=
        hc.congr (fun _ h => (eqn h).symm)
      exact ordinary.norm.mono within
    have cc : ContinuousOn charge K := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun k _ => (continuous i k).domRestrict))
    obtain ⟨bound,paid⟩ := compact.bddAbove_image cc
    refine ⟨max bound 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
    intro z hz i k h
    let k' : Fin (J+1) := ⟨k,Nat.lt_succ_of_le h⟩
    have one : ‖iteratedFDeriv ℝ k (W i) z‖≤∑ l : Fin (J+1),‖iteratedFDeriv ℝ l.val (W i) z‖ :=
      Finset.single_le_sum (fun l _ => norm_nonneg (iteratedFDeriv ℝ l.val (W i) z)) (Finset.mem_univ k')
    have all : (∑ l : Fin (J+1),‖iteratedFDeriv ℝ l.val (W i) z‖)≤charge z :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ => norm_nonneg (iteratedFDeriv ℝ (k : Fin (J+1)).val (W j) z)))
        (Finset.mem_univ i)
    exact one.trans (all.trans ((paid ⟨z,hz,rfl⟩).trans (le_max_left _ _)))

end MaterialPartitionCoordinates


section ActiveMaterialRefinement

/-- Finite selection is made after every original material point has received
its own active window. The selected indices still name those same charts
and windows; each half ball keeps a compact collar inside the full window.
The smooth partition is chosen only after these inclusions are available. -/
theorem finite_active_material_refinement
    (e : M→OpenPartialHomeomorph M Model) (point : M→Model) (active : M→Set Model)
    (target : ∀ x,point x∈(e x).target) (material : ∀ x,(e x).symm (point x)=x)
    (opened : ∀ x,IsOpen (active x)) (present : ∀ x,point x∈active x) :
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x,0<width x ∧ Metric.closedBall (point x) (width x)⊆active x ∩ (e x).target) ∧
      (∀ x∈I,gap≤width x/2) ∧
      (∀ p:M,∃ x∈I,p∈(e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)) ∧
      (∀ x∈I,let core := (e x).symm '' Metric.closedBall (point x) (width x/2)
        IsCompact core ∧
        (e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)⊆core ∧
        core⊆(e x).source ∩ (e x) ⁻¹' active x) ∧
      ∃ part : SmoothPartitionOfUnity ↥I IM M (univ:Set M),
        part.IsSubordinate (fun i => (e i.val).source ∩
          (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2)) ∧
        ∀ p:M,∑ i,part i p=1 := by
  classical
  have each (x:M) : ∃ d>0,
      Metric.closedBall (point x) d⊆active x ∩ (e x).target := by
    obtain ⟨r,positive,inside⟩ := Metric.isOpen_iff.mp
      ((opened x).inter (e x).open_target) (point x) ⟨present x,target x⟩
    exact ⟨r/2,half_pos positive,
      (Metric.closedBall_subset_ball (half_lt_self positive)).trans inside⟩
  choose width positive paid using each
  let U (x:M) := (e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)
  have openU (x:M) : IsOpen (U x) :=
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source Metric.isOpen_ball
  have atSource (x:M) : x∈(e x).source := by
    simpa only [material x] using (e x).map_target (target x)
  have coordinates (x:M) : (e x) x=point x := by
    calc
      (e x) x=(e x) ((e x).symm (point x)) :=
        congrArg (fun p:M => (e x) p) (material x).symm
      _=point x := (e x).right_inv (target x)
  have fullCover : (univ:Set M)⊆⋃ x,U x := by
    intro p _
    refine mem_iUnion.mpr ⟨p,atSource p,?_⟩
    change (e p) p∈Metric.ball (point p) (width p/2)
    rw [coordinates p]
    exact Metric.mem_ball_self (half_pos (positive p))
  obtain ⟨I,selected⟩ := isCompact_univ.elim_finite_subcover U openU fullCover
  have covers (p:M) : ∃ x∈I,p∈U x :=
    by
      obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp (selected (mem_univ p))
      exact ⟨x,hx,hp⟩
  have finiteFloor (J:Finset M) : ∃ d>0,∀ x∈J,d≤width x/2 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert x J _ ih =>
      obtain ⟨d,hd,bound⟩ := ih
      refine ⟨min (width x/2) d,lt_min (half_pos (positive x)) hd,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (bound z hz)
  obtain ⟨gap,gapPos,floor⟩ := finiteFloor I
  have union : (univ:Set M)⊆⋃ i:↥I,U i.val := by
    intro p _
    obtain ⟨x,hx,member⟩ := covers p
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,member⟩
  obtain ⟨part,subordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ
    (fun i:↥I => U i.val) (fun i => openU i.val) union
  refine ⟨I,width,gap,gapPos,fun x=>⟨positive x,paid x⟩,floor,covers,?_,part,subordinate,?_⟩
  · intro x _
    have inner : Metric.closedBall (point x) (width x/2)⊆Metric.ball (point x) (width x) :=
      Metric.closedBall_subset_ball (half_lt_self (positive x))
    have innerTarget : Metric.closedBall (point x) (width x/2)⊆(e x).target :=
      inner.trans (Metric.ball_subset_closedBall.trans ((paid x).trans inter_subset_right))
    refine ⟨(isCompact_closedBall _ _).image_of_continuousOn
      ((e x).continuousOn_symm.mono innerTarget),?_,?_⟩
    · intro p hp
      exact ⟨(e x) p,Metric.ball_subset_closedBall hp.2,(e x).left_inv hp.1⟩
    · rintro _ ⟨z,hz,rfl⟩
      have zPaid := paid x (Metric.ball_subset_closedBall (inner hz))
      refine ⟨(e x).map_target zPaid.2,?_⟩
      change e x ((e x).symm z) ∈ active x
      rw [(e x).right_inv zPaid.2]
      exact zPaid.1
  · intro p
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (mem_univ p)

#print axioms finite_active_material_refinement

end ActiveMaterialRefinement

/-- One finite choice supplies both the physical partition and its globally
smooth Euclidean representatives. The full buffers lie in the active
windows selected before the partition, and every requested derivative
order has one bound for all of these same representatives. -/
theorem finite_active_euclidean_partition
    (e : M→OpenPartialHomeomorph M Model) (maximal : ∀ x,e x∈IsManifold.maximalAtlas IM ∞ M)
    (point : M→Model) (active : M→Set Model)
    (target : ∀ x,point x∈(e x).target) (material : ∀ x,(e x).symm (point x)=x)
    (opened : ∀ x,IsOpen (active x)) (present : ∀ x,point x∈active x) :
    ∃ I : Finset M,∃ width : M→ℝ,∃ gap>0,
      (∀ x,0<width x ∧ Metric.closedBall (point x) (width x)⊆active x ∩ (e x).target) ∧
      (∀ x∈I,gap≤width x/2) ∧
      (∀ p:M,∃ x∈I,p∈(e x).source ∩ (e x) ⁻¹' Metric.ball (point x) (width x/2)) ∧
      ∃ P : SmoothPartitionOfUnity ↥I IM M (univ:Set M),
        P.IsSubordinate (fun i => (e i.val).source ∩
          (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2)) ∧
        (∀ p:M,∑ i,P i p=1) ∧
        let part := fun i:↥I => materialChartPart (e i.val) (P i)
        (∀ i,ContDiff ℝ ∞ (part i) ∧ HasCompactSupport (part i) ∧
          tsupport (part i)⊆active i.val ∧
          EqOn (part i) ((P i : M→ℝ) ∘ ((e i.val).symm:Model→M)) (e i.val).target ∧
          (∀ z,part i z∈Icc (0:ℝ) 1) ∧
          (∀ z∈(e i.val).target,∀ k:ℕ,iteratedFDeriv ℝ k (part i) z=
            iteratedFDeriv ℝ k ((P i : M→ℝ) ∘ ((e i.val).symm:Model→M)) z) ∧
          ∀ k:ℕ,tsupport (iteratedFDeriv ℝ k (part i))⊆active i.val) ∧
        (∀ p:M,∑ i,(e i.val).source.indicator ((part i) ∘ (e i.val:M→Model)) p=1) ∧
        ∀ J:ℕ,∃ C>0,∀ i,∀ k≤J,∀ z:Model,‖iteratedFDeriv ℝ k (part i) z‖≤C := by
  classical
  obtain ⟨I,width,gap,positive,paid,floor,cover,collars,P,subordinate,sum⟩ :=
    finite_active_material_refinement e point active target material opened present
  have buffer (i:↥I) :
      Metric.closedBall (point i.val) (width i.val)⊆(e i.val).target ∩ active i.val :=
    fun _ hz => ⟨((paid i.val).2 hz).2,((paid i.val).2 hz).1⟩
  have physical (i:↥I) :
      tsupport (P i : M→ℝ)⊆(e i.val).source ∩
        (e i.val) ⁻¹' Metric.ball (point i.val) (width i.val/2) := subordinate i
  have realised := finite_euclidean_material_partition P (fun i:↥I => e i.val)
    (fun i => maximal i.val) (fun i => point i.val) (fun i => width i.val)
    (fun i => active i.val) physical buffer
  obtain ⟨each,total,prices⟩ := realised
  refine ⟨I,width,gap,positive,paid,floor,cover,P,subordinate,sum,?_,total,prices⟩
  intro i
  obtain ⟨regular,compact,_,inside,range,jets,support⟩ := each i
  exact ⟨regular,compact,inside,materialChartPart_on_target (e i.val) (P i),range,jets,support⟩

#print axioms finite_active_euclidean_partition

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
