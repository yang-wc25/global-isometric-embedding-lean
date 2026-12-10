import CriticalEmbedding.Coefficients.CompactProjectiveRoots
import Mathlib.Geometry.Manifold.PartitionOfUnity
import CriticalEmbedding.Coefficients.Continuation.CommonElection
import CriticalEmbedding.Coefficients.ColoredSiteElection
import Mathlib.Topology.Order.Lattice

/-! # Cover multiplicity on the actual slow material slab

An arbitrarily small constant offset is added to each member of a smooth
partition. More than `d+1` equal values are excluded simultaneously on the
whole compact set in a manifold of real dimension `d`. The near-maximal
scores yield subordinate nonnegative weights of multiplicity at most `d+1`.
This gives the refinement needed for the section construction without a
triangulation hypothesis on the material manifold.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open Set Function Filter MeasureTheory Manifold
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.ColorRefinement

open Continuation FlagStarRows

section Offsets

variable {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] {d p : ℕ}

/-- One offset tuple excludes every excessive equality in all material
charts and at the boundary of the chosen compact set. -/
theorem ae_no_material_ties (K : Set X) (compact : IsCompact K) (s : X → Fin p → ℝ)
    (sm : ContMDiff I 𝓘(ℝ,Fin p → ℝ) ∞ s) (dim : Module.finrank ℝ V=d) :
    ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)),∀ x∈K,∀ e : Fin (d+2) ↪ Fin p,tieDifferences e (a+s x)≠0 := by
  obtain ⟨C,hC⟩ := compact.elim_finite_subcover (fun c : X => (extChartAt I c).source)
    (fun c => isOpen_extChartAt_source c) (fun x _ => mem_iUnion.mpr ⟨x,mem_extChartAt_source (I := I) x⟩)
  let bad (c : C) (e : Fin (d+2) ↪ Fin p) := {a : Fin p → ℝ | ∃ v∈(extChartAt I c.val).target,
    tieDifferences e (a+s ((extChartAt I c.val).symm v))=0}
  have null (c : C) (e : Fin (d+2) ↪ Fin p) : volume (bad c e)=0 := by
    have null := tie_projection_null e _ (isOpen_extChartAt_target (I := I) c.val)
      (fun v => s ((extChartAt I c.val).symm v))
      (sm.comp_contMDiffOn (contMDiffOn_extChartAt_symm c.val)).contDiffOn (by omega)
    apply measure_mono_null _ null
    rintro a ⟨v,hv,eq⟩
    exact ⟨(a,v),⟨hv,eq⟩,rfl⟩
  have all (c : C) : ∀ᵐ a ∂(volume : Measure (Fin p → ℝ)),∀ e,a∉bad c e :=
    ae_all_iff.mpr (fun e => measure_eq_zero_iff_ae_notMem.mp (null c e))
  filter_upwards [ae_all_iff.mpr all] with a generic
  intro x hx e eq
  obtain ⟨c,hc,has⟩ := mem_iUnion₂.mp (hC hx)
  exact generic ⟨c,hc⟩ e ⟨extChartAt I c x,(extChartAt I c).map_source has,by rwa [(extChartAt I c).left_inv has]⟩

/-- A strict simultaneous gap for at least one comparison in every nominated
excessive sublist. A repeated label is never charged. -/
theorem tieGap {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (s : Y → Fin p → ℝ) (hs : Continuous s)
    (ht : ∀ y,∀ e : Fin (d+2) ↪ Fin p,tieDifferences e (s y)≠0) :
    ∃ δ : ℝ,0<δ ∧ ∀ y,∀ e : Fin (d+2) ↪ Fin p,∃ j : Fin (d+1),δ < |s y (e j.succ)-s y (e 0)| := by
  have each (e : Fin (d+2) ↪ Fin p) : ∀ᶠ t in 𝓝 (0:ℝ),∀ y,∃ j : Fin (d+1),t < |s y (e j.succ)-s y (e 0)| := by
    apply compact_mark_eventually (0 : ℝ) (fun v : ℝ × Y =>
      ∃ j : Fin (d+1), v.1 < |s v.2 (e j.succ) - s v.2 (e 0)|)
    intro y
    obtain ⟨j,hj⟩ : ∃ j,tieDifferences e (s y) j≠0 := by
      by_contra! h
      exact ht y e (funext h)
    have eq : 0 < |s y (e j.succ)-s y (e 0)| := abs_pos.mpr hj
    have fn : Continuous (fun v : ℝ × Y => |s v.2 (e j.succ)-s v.2 (e 0)|) :=
      ((((continuous_apply _).comp hs).comp continuous_snd).sub (((continuous_apply _).comp hs).comp continuous_snd)).abs
    filter_upwards [(isOpen_lt continuous_fst fn).mem_nhds eq] with v hv
    exact ⟨j,hv⟩
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr each)
  refine ⟨r/2,half_pos hr,fun y e => ?_⟩
  exact ball (by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hr)] using half_lt_self hr) e y

end Offsets

section Weights

variable {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless] [TopologicalSpace X]
  [ChartedSpace H X] [T2Space X] [SigmaCompactSpace X] [IsManifold I ∞ X] {d p : ℕ}

include I in
/-- A finite, arbitrarily prescribed open cover has continuous subordinate
weights with at most `d+1` active labels. The original labels are retained. -/
theorem boundedMultiplicity (K : Set X) (compact : IsCompact K) (U : Fin p → Set X)
    (op : ∀ i,IsOpen (U i)) (cover : K ⊆ ⋃ i,U i) (dim : Module.finrank ℝ V=d) :
    ∃ w : Fin p → X → ℝ,(∀ i,Continuous (w i)) ∧ (∀ i x,0≤w i x) ∧
      (∀ x∈K,∃ i,0<w i x) ∧ (∀ x∈K,∀ i,0<w i x → x∈U i) ∧
        ∀ x∈K,(Finset.univ.filter (fun i => 0<w i x)).card≤d+1 := by
  classical
  by_cases hp : p=0
  · subst p
    have no (x : X) (hx : x∈K) : False := by
      obtain ⟨i,_⟩ := mem_iUnion.mp (cover hx)
      exact Fin.elim0 i
    exact ⟨fun _ _ => 0,fun _ => continuous_const,fun _ _ => le_rfl,fun x hx => (no x hx).elim,
      fun x hx => (no x hx).elim,fun x hx => (no x hx).elim⟩
  letI : NeZero p := ⟨hp⟩
  obtain ⟨χ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I compact.isClosed U op cover
  let s (x : X) (i : Fin p) := χ i x
  have sm : ContMDiff I 𝓘(ℝ,Fin p → ℝ) ∞ s := contMDiff_pi_module_iff.mpr fun i => (χ i).contMDiff
  let r : ℝ := (8*((p:ℝ)+1))⁻¹
  have hr : 0<r := by dsimp [r]; positivity
  have idr : 8*((p:ℝ)+1)*r=1 := mul_inv_cancel₀ (by positivity)
  let B := Metric.ball (0 : Fin p → ℝ) r
  have hb : 0<volume B := Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hr⟩
  have ae := ae_no_material_ties (I := I) K compact s sm dim
  obtain ⟨a,ha,tie⟩ := ((frequently_ae_mem_iff.mpr hb.ne').and_eventually ae).exists
  have small (i : Fin p) : |a i|<r := by
    have b : ‖a‖<r := by simpa only [B,Metric.mem_ball,dist_zero_right] using ha
    simpa only [Real.norm_eq_abs] using (pi_norm_lt_iff hr).mp b i
  let f (x : X) (i : Fin p) := a i+χ i x
  have cf : Continuous f := continuous_pi fun i => continuous_const.add (χ i).contMDiff.continuous
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  obtain ⟨δ,hδ,gap⟩ := tieGap (fun y : K => f y.val) (cf.comp continuous_subtype_val)
    (fun y e => tie y.val y.property e)
  let τ := min δ r
  have hτ : 0<τ := lt_min hδ hr
  let top (x : X) := Finset.univ.sup' Finset.univ_nonempty (f x)
  have ct : Continuous top := Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => (continuous_apply i).comp cf
  have leTop (i : Fin p) (x : X) : f x i≤top x := Finset.le_sup' _ (Finset.mem_univ i)
  let w (i : Fin p) (x : X) := max 0 (f x i-top x+τ)
  have active (i : Fin p) (x : X) : 0<w i x ↔ top x-τ<f x i := by
    change 0<max 0 _ ↔ _
    rw [lt_max_iff]
    constructor <;> intro h
    · rcases h with h|h <;> linarith
    · exact Or.inr (by linarith)
  have posMax (x : X) (hx : x∈K) : 3*r<top x := by
    have sum : ∑ i,χ i x=1 := by simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
    obtain ⟨i,hi⟩ : ∃ i : Fin p,4*r<χ i x := by
      by_contra! low
      have smallSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
      simp only [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at smallSum
      nlinarith
    have h₀ := (abs_lt.mp (small i)).1
    exact (show 3*r<f x i by dsimp [f]; linarith).trans_le (leTop i x)
  refine ⟨w,fun i => continuous_const.max ((((continuous_apply i).comp cf).sub ct).add continuous_const),
    fun _ _ => le_max_left _ _,?_,?_,?_⟩
  · intro x _
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty (f x)
    exact ⟨i,(active i x).mpr (by change top x-τ<f x i; change top x=f x i at hi; linarith)⟩
  · intro x hx i hi
    apply sub i (subset_tsupport (χ i) _)
    have h₀ := (active i x).mp hi
    have h₁ := posMax x hx
    have h₂ := (abs_lt.mp (small i)).2
    have h₃ : τ≤r := min_le_right _ _
    change top x-τ < a i+χ i x at h₀
    exact ne_of_gt (by linarith)
  · intro x hx
    by_contra! big
    let activeSet := Finset.univ.filter (fun i => 0<w i x)
    change d + 1 < activeSet.card at big
    obtain ⟨S,hS,size⟩ := Finset.exists_subset_card_eq (s := activeSet) (Nat.succ_le_of_lt big)
    let enum : Fin (d+2) ≃ S := (Fintype.equivFinOfCardEq (by simpa using size)).symm
    let e : Fin (d+2) ↪ Fin p := enum.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have low (j : Fin (d+2)) : top x-τ<f x (e j) :=
      (active _ _).mp ((Finset.mem_filter.mp (hS (enum j).property)).2)
    obtain ⟨j,strict⟩ := gap (⟨x,hx⟩ : K) e
    change δ < |f x (e j.succ)-f x (e 0)| at strict
    have sep : |f x (e j.succ)-f x (e 0)|<δ := by
      rw [abs_lt]
      constructor <;> linarith [low j.succ,low 0,leTop (e j.succ) x,leTop (e 0) x,min_le_left δ r]
    exact (not_lt_of_ge sep.le) strict

end Weights

section Colors

variable {Y ι : Type*} [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The weight of a nonempty strict upper level set. A positive weight forces
every member to have strictly larger score than every excluded label. -/
def levelWeight (s : Finset ι) (w : ι → ℝ) : ℝ :=
  if ne : s.Nonempty then
    max 0 (s.inf' ne w - if nc : sᶜ.Nonempty then sᶜ.sup' nc w else 0)
  else 0

theorem levelWeight_nonneg (s : Finset ι) (w : ι → ℝ) : 0≤levelWeight s w := by
  unfold levelWeight
  split <;> first | exact le_max_left _ _ | exact le_rfl

theorem levelWeight_continuous (s : Finset ι) (w : ι → Y → ℝ) (hc : ∀ i,Continuous (w i)) :
    Continuous (fun y => levelWeight s (fun i => w i y)) := by
  classical
  by_cases ne : s.Nonempty
  · by_cases nc : sᶜ.Nonempty
    · simp only [levelWeight,dif_pos ne,dif_pos nc]
      exact continuous_const.max ((Continuous.finset_inf'_apply ne (fun i _ => hc i)).sub
        (Continuous.finset_sup'_apply nc (fun i _ => hc i)))
    · simp only [levelWeight,dif_pos ne,dif_neg nc,sub_zero]
      exact continuous_const.max (Continuous.finset_inf'_apply ne (fun i _ => hc i))
  · simp only [levelWeight,dif_neg ne]
    exact continuous_const

theorem levelWeight_spec {s : Finset ι} {w : ι → ℝ} (hn : ∀ i,0≤w i) (live : 0<levelWeight s w) :
    s.Nonempty ∧ (∀ i∈s,0<w i) ∧ ∀ i∈s,∀ j∉s,w j<w i := by
  classical
  by_cases ne : s.Nonempty
  · refine ⟨ne,?_,?_⟩
    · intro i hi
      by_cases nc : sᶜ.Nonempty
      · let j := nc.choose
        have low := Finset.le_sup' w nc.choose_spec
        have up := Finset.inf'_le w hi
        simp only [levelWeight,dif_pos ne,dif_pos nc,lt_max_iff,lt_irrefl,false_or] at live
        linarith [hn j]
      · simp only [levelWeight,dif_pos ne,dif_neg nc,sub_zero,lt_max_iff,lt_irrefl,false_or] at live
        exact live.trans_le (Finset.inf'_le _ hi)
    · intro i hi j hj
      have mem : j∈sᶜ := Finset.mem_compl.mpr hj
      have nc : sᶜ.Nonempty := ⟨j,mem⟩
      simp only [levelWeight,dif_pos ne,dif_pos nc,lt_max_iff,lt_irrefl,false_or] at live
      linarith [Finset.le_sup' w mem,Finset.inf'_le w hi]
  · simp [levelWeight,ne] at live

theorem live_levels_chain {s t : Finset ι} {w : ι → ℝ} (hn : ∀ i,0≤w i)
    (hs : 0<levelWeight s w) (ht : 0<levelWeight t w) : s⊆t ∨ t⊆s := by
  classical
  by_cases st : s⊆t
  · exact Or.inl st
  right
  by_contra ts
  obtain ⟨i,hi,nit⟩ := Finset.not_subset.mp st
  obtain ⟨j,hj,njs⟩ := Finset.not_subset.mp ts
  exact (not_lt_of_ge ((levelWeight_spec hn hs).2.2 i hi j njs).le) ((levelWeight_spec hn ht).2.2 j hj i nit)

theorem live_levels_same_size {s t : Finset ι} {w : ι → ℝ} (hn : ∀ i,0≤w i)
    (hs : 0<levelWeight s w) (ht : 0<levelWeight t w) (size : s.card=t.card) : s=t := by
  rcases live_levels_chain hn hs ht with h|h
  · exact Finset.eq_of_subset_of_card_le h size.ge
  · exact (Finset.eq_of_subset_of_card_le h size.le).symm

/-- The positive support itself always has positive level weight, including
when all labels are positive and the exterior maximum has an empty index. -/
theorem exists_live_level {w : ι → ℝ} (hn : ∀ i,0≤w i) (some : ∃ i,0<w i) :
    ∃ s : Finset ι,0<levelWeight s w := by
  classical
  let s := Finset.univ.filter (fun i => 0<w i)
  have ne : s.Nonempty := by obtain ⟨i,hi⟩ := some; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have low : 0<s.inf' ne w := by
    obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_inf' (s := s) ne w
    rw [eq]
    exact (Finset.mem_filter.mp hi).2
  by_cases nc : sᶜ.Nonempty
  · have zero : sᶜ.sup' nc w=0 := by
      obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup' (s := sᶜ) nc w
      rw [eq]
      exact le_antisymm (le_of_not_gt (fun h => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (hn i)
    exact ⟨s,by simp [levelWeight,ne,nc,zero,lt_max_iff,low]⟩
  · exact ⟨s,by simp [levelWeight,ne,nc,lt_max_iff,low]⟩

/-- From any bounded-order subordinate weights, produce a normalized finite
partition colored by cardinality. At most one label of each color can occur
at a point, and every active label retains a point of its original support. -/
theorem coloredWeights (w : ι → Y → ℝ) (hc : ∀ i,Continuous (w i)) (hn : ∀ i y,0≤w i y)
    (live : ∀ y,∃ i,0<w i y) (order : ∀ y,(Finset.univ.filter (fun i => 0<w i y)).card≤d+1) :
    let S := {s : Finset ι // s.Nonempty ∧ s.card≤d+1}
    ∃ W : S → Y → ℝ,(∀ s,Continuous (W s)) ∧ (∀ s y,0≤W s y) ∧ (∀ y,∑ s,W s y=1) ∧
    (∀ y s,0<W s y → ∀ i∈s.val,0<w i y) ∧
      ∀ y s t,0<W s y → 0<W t y → s.val.card=t.val.card → s=t := by
  classical
  intro S
  let f (s : Finset ι) (y : Y) := levelWeight s (fun i => w i y)
  have name (s : Finset ι) (y : Y) (h : 0<f s y) : s.Nonempty ∧ s.card≤d+1 := by
    have spec := levelWeight_spec (fun i => hn i y) h
    have sub : s⊆Finset.univ.filter (fun i => 0<w i y) := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,spec.2.1 i hi⟩
    exact ⟨spec.1,(Finset.card_le_card sub).trans (order y)⟩
  let total (y : Y) := ∑ s : S,f s.val y
  have pos (y : Y) : 0<total y := by
    obtain ⟨s,hs⟩ := exists_live_level (fun i => hn i y) (live y)
    exact Finset.sum_pos' (fun s _ => levelWeight_nonneg s.val _) ⟨⟨s,name s y hs⟩,Finset.mem_univ _,hs⟩
  have smooth : Continuous total := continuous_finset_sum _ fun s _ => levelWeight_continuous s.val w hc
  refine ⟨fun s y => f s.val y/total y,fun s => (levelWeight_continuous s.val w hc).div smooth (fun y => (pos y).ne'),
    fun s y => div_nonneg (levelWeight_nonneg _ _) (pos y).le,?_,?_,?_⟩
  · intro y
    rw [← Finset.sum_div,show (∑ s : S,f s.val y)=total y from rfl,div_self (pos y).ne']
  · intro y s h
    exact (levelWeight_spec (fun i => hn i y) ((div_pos_iff_of_pos_right (pos y)).mp h)).2.1
  · intro y s t hs ht eq
    exact Subtype.ext (live_levels_same_size (fun i => hn i y) ((div_pos_iff_of_pos_right (pos y)).mp hs)
      ((div_pos_iff_of_pos_right (pos y)).mp ht) eq)

end Colors

section Material

variable {n p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M] {lo hi : ℝ}

local notation "Slo" => M × Icc lo hi
local notation "Full" => M × ℝ
local notation "IS" => (ModelWithCorners.prod 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ))

/-- A finite open cover of the actual closed slow slab receives a partition
with `n+2` colors. A positive index belongs to every original open set named
by that index. The same conclusion holds at either pulse endpoint. -/
theorem material_slab_colored_weights (ord : lo≤hi) (U : Fin p → Set Slo)
    (op : ∀ i,IsOpen (U i)) (cover : ∀ y,∃ i,y∈U i) :
    ∃ W : UpperSite p (n+2) → Slo → ℝ,(∀ s,Continuous (W s)) ∧ (∀ s y,0≤W s y) ∧
      (∀ y,∑ s,W s y=1) ∧ (∀ y s,0<W s y → ∀ i∈s.val,y∈U i) ∧
        ∀ y s t,0<W s y → 0<W t y → upperSiteColor s=upperSiteColor t → s=t := by
  classical
  let K : Set Full := (univ : Set M) ×ˢ Icc lo hi
  let clip (t : ℝ) : Icc lo hi :=
    ⟨max lo (min t hi), le_max_left _ _, max_le ord (min_le_right _ _)⟩
  have cclip : Continuous clip :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have fixed (t : Icc lo hi) : clip t.val = t := by
    apply Subtype.ext
    exact (congrArg (max lo) (min_eq_left t.property.2)).trans (max_eq_right t.property.1)
  let ret (x : Full) : Slo := (x.1,clip x.2)
  let emb (y : Slo) : Full := (y.1,y.2.val)
  have cr : Continuous ret := continuous_fst.prodMk (cclip.comp continuous_snd)
  have ce : Continuous emb := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have fix (y : Slo) : ret (emb y)=y := Prod.ext rfl (fixed y.2)
  have mem (y : Slo) : emb y∈K := ⟨mem_univ _,y.2.property⟩
  let V (i : Fin p) := ret ⁻¹' U i
  have all : K ⊆ ⋃ i,V i := fun x _ => mem_iUnion.mpr (cover (ret x))
  have dim : Module.finrank ℝ (CriticalEmbedding.E n × ℝ)=n+1 := by simp [Module.finrank_prod,CriticalEmbedding.E]
  obtain ⟨w,cw,nw,live,paid,order⟩ := boundedMultiplicity (I := IS) K (isCompact_univ.prod isCompact_Icc)
    V (fun i => (op i).preimage cr) all dim
  obtain ⟨W,cW,nW,one,support,color⟩ := coloredWeights (d := n+1) (fun i y => w i (emb y))
    (fun i => (cw i).comp ce) (fun i y => nw i (emb y)) (fun y => live (emb y) (mem y))
      (fun y => order (emb y) (mem y))
  refine ⟨W,cW,nW,one,?_,?_⟩
  · intro y s h i hi
    have inside := paid (emb y) (mem y) i (support y s h i hi)
    change ret (emb y)∈U i at inside
    rwa [fix] at inside
  · intro y s t hs ht eql
    apply color y s t hs ht
    have sv := Finset.card_pos.mpr s.property.1
    have tv := Finset.card_pos.mpr t.property.1
    have named := congrArg Fin.val eql
    change s.val.card-1=t.val.card-1 at named
    omega

end Material

#print axioms material_slab_colored_weights
#print axioms ae_no_material_ties
#print axioms boundedMultiplicity
#print axioms coloredWeights

end CriticalEmbedding.Coefficients.ColorRefinement
