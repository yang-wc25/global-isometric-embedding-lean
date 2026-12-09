import CriticalEmbedding.Coefficients.NativeColorCores
import CriticalEmbedding.Coefficients.NativeColorRefinement

/-! # Evaluation of the material section on the closed pulse slab

A partition on a common refinement chooses at most one core of each color
at a slow point. The color weights evaluate the actual simplex map assigned
to the intersecting named cores. Finite closed pasting proves continuity
where weights disappear or the chosen simplex changes.
-/

noncomputable section
open Set Function Filter Manifold
open scoped Classical BigOperators Topology ContDiff

namespace CriticalEmbedding.Coefficients.ColorCarrier

variable {k : ℕ} {Y X : Type*} [MetricSpace Y] [CompactSpace Y] [TopologicalSpace X]
  {O : Set (Y×X)} (A : CoreStage O k k)

/-- Finite normalized weights are evaluated by color, without changing
their total mass when distinct fine names are sent to the same core. -/
theorem section_of_weights {J : Type*} [Fintype J] (l : J → CoreName k Y) (named : ∀ j,l j∈A.names)
    (w : J → Y → ℝ) (cont : ∀ j,Continuous (w j)) (positive : ∀ j y,0≤w j y)
    (total : ∀ y,∑ j,w j y=1) (lands : ∀ j y,0<w j y → y∈A.core (l j))
    (single : ∀ y i j,0<w i y → 0<w j y → (l i).1=(l j).1 → l i=l j) :
    ∃ F : C(Y,X),∀ y,(y,F y)∈O := by
  classical
  let score (c : Fin k) (y : Y) := ∑ j,if (l j).1=c then w j y else 0
  have cp (c : Fin k) : Continuous (score c) := by
    apply continuous_finset_sum
    intro j _
    by_cases eq : (l j).1=c
    · simpa [eq] using cont j
    · simpa only [if_neg eq] using (continuous_const : Continuous (fun _ : Y => (0 : ℝ)))
  have nonneg (c : Fin k) (y : Y) : 0≤score c y := Finset.sum_nonneg
    (fun j _ => by split_ifs <;> first | exact positive j y | exact le_rfl)
  have one (y : Y) : ∑ c,score c y=1 := by
    unfold score
    rw [Finset.sum_comm]
    simpa using total y
  have upper (c : Fin k) (y : Y) : score c y≤1 := by
    rw [← one y]
    exact Finset.single_le_sum (fun i _ => nonneg i y) (Finset.mem_univ c)
  let b (y : Y) : Bary (Fin k) := ⟨fun i => ⟨score i y,nonneg i y,upper i y⟩,one y⟩
  have cb : Continuous b := (continuous_pi (fun i => (cp i).subtype_mk _)).subtype_mk _
  let keys := A.names.powerset.filter (liveCore A.names A.core)
  let S := ↥keys
  have live (s : S) : liveCore A.names A.core s.val := (Finset.mem_filter.mp s.property).2
  have key (s : Finset (CoreName k Y)) (h : liveCore A.names A.core s) : s∈keys :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1,h⟩
  let area (s : S) : Set Y := {y | meeting A.core s.val y ∧ ∀ j,l j∉s.val → w j y=0}
  have closed (s : S) : IsClosed (area s) := by
    change IsClosed ({y : Y | ∀ i,∀ _ : i∈s.val,y∈A.core i} ∩ {y : Y | ∀ j,∀ _ : l j∉s.val,w j y=0})
    apply IsClosed.inter
    · simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ => A.closed i
    · simp only [setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (cont j) continuous_const
  have cover (y : Y) : ∃ s,y∈area s := by
    let pos := Finset.univ.filter (fun j => 0<w j y)
    let s := pos.image l
    have tangent (i) (hi : i∈s) : ∃ j,0<w j y ∧ l j=i := by
      obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hi
      exact ⟨j,(Finset.mem_filter.mp hj).2,eq⟩
    have fits : meeting A.core s y := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := tangent i hi
      exact lands j y hj
    have paid : liveCore A.names A.core s := by
      refine ⟨?_,?_,y,fits⟩
      · intro i hi
        obtain ⟨j,_,rfl⟩ := tangent i hi
        exact named j
      · intro i hi i' hi' eq
        obtain ⟨j,hj,rfl⟩ := tangent i hi
        obtain ⟨j',hj',rfl⟩ := tangent i' hi'
        exact single y j j' hj hj' eq
    refine ⟨⟨s,key s paid⟩,fits,?_⟩
    intro j nj
    exact le_antisymm (le_of_not_gt (fun h => nj (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))) (positive j y)
  have onFace (s : S) (y : Y) (hy : y∈area s) : b y∈face (colors coreColor s.val) := by
    intro i ni
    change (∑ j,if (l j).1=i then w j y else 0)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases eq : (l j).1=i
    · rw [if_pos eq]
      exact hy.2 j (fun h => ni (Finset.mem_image.mpr ⟨l j,h,eq⟩))
    · rw [if_neg eq]
  let f (s : S) : C(area s,X) := (A.cells.map s.val (live s)).comp
    ⟨fun u => ⟨b u.val,onFace s u.val u.property⟩,(cb.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F,glued⟩ := paste_closed area closed cover f (by
    intro y s t hs ht
    let r := s.val∩t.val
    have sub : r⊆s.val := Finset.inter_subset_left
    have paid : liveCore A.names A.core r :=
      ⟨sub.trans (live s).1,colorful_mono (live s).2.1 sub,y,fun i hi => hs.1 i (sub hi)⟩
    let ri : S := ⟨r,key r paid⟩
    have here : y∈area ri := by
      refine ⟨(fun i hi => hs.1 i (sub hi)),?_⟩
      intro j out
      by_cases has : l j∈s.val
      · exact ht.2 j (fun h => out (Finset.mem_inter.mpr ⟨has,h⟩))
      · exact hs.2 j has
    let v : face (colors coreColor r) := ⟨b y,onFace ri y here⟩
    exact (A.cells.agree r s.val paid (live s) sub v).trans
      (A.cells.agree r t.val paid (live t) Finset.inter_subset_right v).symm)
  refine ⟨F,fun y => ?_⟩
  obtain ⟨s,hs⟩ := cover y
  rw [glued y s hs]
  exact A.good s.val (live s) y hs.1 ⟨b y,onFace s y hs⟩

section Slab

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [CompactSpace M] [T2Space M] {lo hi : ℝ}
local notation "Slab" => M × Icc lo hi

/-- Apply the finite closed cover and simplex construction to the actual
closed slow slab. The only fiber datum is extension over a simplex in the
permitted dimension, including the empty boundary of a vertex. -/
theorem material_section_of_face_fillings (ord : lo≤hi) (O : Set (Slab×X)) (op : IsOpen O)
    (fill : ∀ y : Slab,FillsFaces (Fin (n+2)) {x : X // (y,x)∈O}) :
    ∃ F : C(Slab,X),∀ y,(y,F y)∈O := by
  classical
  letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (CriticalEmbedding.E n) M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨A⟩ := all_cores O op (n+2) fill
  let pick (i : Fin (n+2)) (y : Slab) := (A.cover i i.isLt y).choose
  have info (i : Fin (n+2)) (y : Slab) : pick i y∈A.names ∧ (pick i y).1=i ∧ y∈interior (A.core (pick i y)) :=
    (A.cover i i.isLt y).choose_spec
  let V (a : Slab) := ⋂ i : Fin (n+2),interior (A.core (pick i a))
  have vo (a : Slab) : IsOpen (V a) := isOpen_iInter_of_finite fun _ => isOpen_interior
  have va (a : Slab) : a∈V a := mem_iInter.mpr fun i => (info i a).2.2
  obtain ⟨H,covers⟩ := isCompact_univ.elim_finite_subcover V vo (fun a _ => mem_iUnion.mpr ⟨a,va a⟩)
  let enum : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (by simp)).symm
  let U (i : Fin H.card) := V (enum i).val
  have all (y : Slab) : ∃ i,y∈U i := by
    obtain ⟨a,ha,hy⟩ := mem_iUnion₂.mp (covers (mem_univ y))
    let key : H := ⟨a,ha⟩
    exact ⟨enum.symm key,by simpa only [U,Equiv.apply_symm_apply] using hy⟩
  obtain ⟨W,cW,nW,one,sub,unique⟩ :=
    ColorRefinement.material_slab_colored_weights (n := n) ord U (fun i => vo _) all
  let anchor (s : UpperSite H.card (n+2)) := (enum (upperSiteLabel s)).val
  let l (s : UpperSite H.card (n+2)) := pick (upperSiteColor s) (anchor s)
  apply section_of_weights A l (fun s => (info _ _).1) W cW nW one
  · intro s y hw
    have good : y∈V (anchor s) := sub y s hw (upperSiteLabel s) s.property.1.choose_spec
    exact interior_subset (mem_iInter.mp good (upperSiteColor s))
  · intro y s t hs ht eq
    have col : upperSiteColor s=upperSiteColor t := ((info _ _).2.1).symm.trans (eq.trans (info _ _).2.1)
    exact congrArg l (unique y s t hs ht col)

end «Slab»

#print axioms section_of_weights
#print axioms material_section_of_face_fillings
end CriticalEmbedding.Coefficients.ColorCarrier
