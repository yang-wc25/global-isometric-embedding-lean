import CriticalEmbedding.Coefficients.NativeSimplexCarriers
import CriticalEmbedding.Incidence.IncidenceCover

/-! # The closed core covers and their face maps

At each anchor the previously chosen faces meeting that point determine an
actual finite complex. Its cone is filled in that fiber, buffered by
openness, and assigned to one member of a finite closed shrinking. Every
intersection with one new core uses the cone of that core's own anchor.
-/

noncomputable section
open Set Function Filter
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier

variable {k : ℕ} {Y X : Type*} [MetricSpace Y] [CompactSpace Y] [TopologicalSpace X]

abbrev CoreName (k : ℕ) (Y : Type*) := Fin k × Y

def coreColor (l : CoreName k Y) := l.1

def meeting (K : CoreName k Y → Set Y) (s : Finset (CoreName k Y)) (y : Y) :=
  ∀ l∈s,y∈K l

def liveCore (L : Finset (CoreName k Y)) (K : CoreName k Y → Set Y) (s : Finset (CoreName k Y)) :=
  s⊆L ∧ colorful coreColor s ∧ ∃ y,meeting K s y

structure CoreStage (O : Set (Y×X)) (k j : ℕ) where
  names : Finset (CoreName k Y)
  core : CoreName k Y → Set Y
  closed : ∀ l,IsClosed (core l)
  earlier : ∀ l∈names,l.1.val<j
  cover : ∀ i : Fin k,i.val<j → ∀ y : Y,∃ l∈names,l.1=i ∧ y∈interior (core l)
  cells : Family coreColor (liveCore names core) X
  good : ∀ s (h : liveCore names core s) (y : Y),meeting core s y →
    ∀ w : face (colors coreColor s),(y,cells.map s h w)∈O

/-- All old names in a face of this cone must contain its own anchor. -/
def coneCell (L : Finset (CoreName k Y)) (K : CoreName k Y → Set Y)
    (j : Fin k) (a : Y) (s : Finset (CoreName k Y)) :=
  s⊆insert (j,a) L ∧ colorful coreColor s ∧ ∀ l∈s,l≠(j,a) → a∈K l

def atAnchor (L : Finset (CoreName k Y)) (K : CoreName k Y → Set Y) (a : Y) (s : Finset (CoreName k Y)) :=
  s⊆L ∧ colorful coreColor s ∧ meeting K s a

theorem live_of_anchor {L : Finset (CoreName k Y)} {K : CoreName k Y → Set Y}
    {a : Y} {s : Finset (CoreName k Y)} (h : atAnchor L K a s) : liveCore L K s :=
  ⟨h.1,h.2.1,a,h.2.2⟩

theorem anchor_to_cone {L : Finset (CoreName k Y)} {K : CoreName k Y → Set Y}
    {a : Y} (j : Fin k) {s : Finset (CoreName k Y)} (h : atAnchor L K a s) : coneCell L K j a s :=
  ⟨h.1.trans (Finset.subset_insert _ _),h.2.1,fun l hl _ => h.2.2 l hl⟩

/-- Each cone map has a common base neighborhood, including every old face.
The old simplices are fixed as maps into the ambient path space. -/
structure AnchorCone {O : Set (Y×X)} {j : ℕ} (A : CoreStage O k j) (c : Fin k) (a : Y) where
  zone : Set Y
  zoneOpen : IsOpen zone
  inside : a∈zone
  oldNames : ∀ y∈zone,∀ l∈A.names,y∈A.core l → a∈A.core l
  maps : Family coreColor (coneCell A.names A.core c a) X
  old : ∀ s (h : atAnchor A.names A.core a s),
    maps.map s (anchor_to_cone c h)=A.cells.map s (live_of_anchor h)
  good : ∀ y∈zone,∀ s (h : coneCell A.names A.core c a s) (w : face (colors coreColor s)),(y,maps.map s h w)∈O

theorem build_anchor_cone {O : Set (Y×X)} (op : IsOpen O) {j : ℕ} (A : CoreStage O k j)
    (c : Fin k) (a : Y) (fills : FillsFaces (Fin k) {x : X // (a,x)∈O}) :
    Nonempty (AnchorCone A c a) := by
  classical
  let P := atAnchor A.names A.core a
  let V := coneCell A.names A.core c a
  let F := {x : X // (a,x)∈O}
  let base : Family coreColor P F := {
    map := fun s h => ⟨fun w => ⟨A.cells.map s (live_of_anchor h) w,A.good s (live_of_anchor h) a h.2.2 w⟩,
      (A.cells.map s (live_of_anchor h)).continuous.subtype_mk _⟩
    agree := fun s t hs ht st w => Subtype.ext (A.cells.agree s t (live_of_anchor hs) (live_of_anchor ht) st w) }
  have pd s t (st : s⊆t) (h : P t) : P s := ⟨st.trans h.1,colorful_mono h.2.1 st,fun l hl => h.2.2 l (st hl)⟩
  have vd s t (st : s⊆t) (h : V t) : V s := ⟨st.trans h.1,colorful_mono h.2.1 st,fun l hl => h.2.2 l (st hl)⟩
  obtain ⟨E,prev⟩ := extend_complex coreColor P V (fun _ => anchor_to_cone c) pd vd (fun _ h => h.2.1) fills base
  let Fg : Family coreColor V X := {
    map := fun s h => ⟨fun w => (E.map s h w).val,continuous_subtype_val.comp (E.map s h).continuous⟩
    agree := fun s t hs ht st w => congrArg Subtype.val (E.agree s t hs ht st w) }
  let keys := (insert (c,a) A.names).powerset.filter V
  have named {s} (h : V s) : s∈keys := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1,h⟩
  let fn (s : keys) := Fg.map s.val (Finset.mem_filter.mp s.property).2
  obtain ⟨B,bo,ba,good,keep⟩ := common_cone_neighborhood O op a fn
    (fun s w => (E.map s.val (Finset.mem_filter.mp s.property).2 w).property)
    (fun l : A.names => A.core l.val) (fun l => A.closed l.val)
  refine ⟨⟨B,bo,ba,fun y h l hl => keep y h ⟨l,hl⟩,Fg,?_,fun y h s hs w => good y h ⟨s,named hs⟩ w⟩⟩
  intro s h
  apply ContinuousMap.ext
  intro w
  exact congrArg (fun u : C(face (colors coreColor s),F) => (u w).val) (prev s h)

/-- The initial stage has no nonempty simplex or color. Its potential empty
cell has empty domain, independently of whether the slow space is empty. -/
def start_cores (O : Set (Y×X)) (k : ℕ) : CoreStage O k 0 := by
  classical
  have none (s : Finset (CoreName k Y)) (h : s⊆∅) (w : face (colors coreColor s)) : False := by
    have empty : s=∅ := le_antisymm h (Finset.empty_subset _)
    have live := nonempty_of_mem_face w.property
    simpa [colors,empty] using live
  exact {
    names := ∅
    core := fun _ => ∅
    closed := fun _ => isClosed_empty
    earlier := fun _ h => (Finset.notMem_empty _ h).elim
    cover := fun i h => (Nat.not_lt_zero _ h).elim
    cells := {map := fun s h => ⟨fun w => (none s h.1 w).elim,by
                                apply continuous_iff_continuousAt.mpr
                                intro w
                                exact (none s h.1 w).elim⟩
              agree := fun s _ h _ _ w => (none s h.1 w).elim}
    good := fun s h _ _ w => (none s h.1 w).elim }

/-- Change the core at the new color and leave all older names unchanged. -/
def addCore (K : CoreName k Y → Set Y) (c : Fin k) (B : Y → Set Y) (l : CoreName k Y) :=
  if l.1=c then B l.2 else K l

theorem addCore_old {K : CoreName k Y → Set Y} {c : Fin k} {B : Y → Set Y} {l : CoreName k Y}
    (h : l.1≠c) : addCore K c B l=K l := if_neg h

theorem addCore_fresh {K : CoreName k Y → Set Y} {c : Fin k} {B : Y → Set Y} (a : Y) :
    addCore K c B (c,a)=B a := if_pos rfl

/-- Install one further closed cover, keeping the chosen maps on all old
faces. Two comparable cells that meet the new color use the same anchor. -/
theorem extend_cores {O : Set (Y×X)} (op : IsOpen O) (fill : ∀ y : Y,FillsFaces (Fin k) {x : X // (y,x)∈O})
    {j : ℕ} (A : CoreStage O k j) (hj : j<k) : Nonempty (CoreStage O k (j+1)) := by
  classical
  let c : Fin k := ⟨j,hj⟩
  let E (a : Y) := Classical.choice (build_anchor_cone op A c a (fill a))
  obtain ⟨H,B,buffer,cover⟩ := Incidence.exists_finite_compact_cores (univ : Set Y) isCompact_univ
    (fun a => (E a).zone) (fun a => (E a).zoneOpen) (fun y _ => mem_iUnion.mpr ⟨y,(E y).inside⟩)
  let L := A.names ∪ H.image (fun a => (c,a))
  let K := addCore A.core c B
  let P := liveCore L K
  have early (l : CoreName k Y) (hl : l∈A.names) : l.1≠c := by
    intro eq
    have less := A.earlier l hl
    have same := congrArg Fin.val eq
    change l.1.val=j at same
    omega
  have oldK (l : CoreName k Y) (hl : l∈A.names) : K l=A.core l := addCore_old (early l hl)
  have oldFace (s : Finset (CoreName k Y)) (hs : P s) (old : s⊆A.names) : liveCore A.names A.core s := by
    obtain ⟨y,hy⟩ := hs.2.2
    exact ⟨old,hs.2.1,y,fun l hl => (oldK l (old hl)) ▸ hy l hl⟩
  have hasNew (s : Finset (CoreName k Y)) (hs : P s) (ns : ¬s⊆A.names) : ∃ a : Y,(c,a)∈s := by
    obtain ⟨l,hl,nl⟩ := Finset.not_subset.mp ns
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp ((Finset.mem_union.mp (hs.1 hl)).resolve_left nl)
    exact ⟨a,eq.symm ▸ hl⟩
  have only (s : Finset (CoreName k Y)) (hs : P s) (a : Y) (na : (c,a)∈s)
      (l : CoreName k Y) (hl : l∈s) (ne : l≠(c,a)) : l∈A.names := by
    rcases Finset.mem_union.mp (hs.1 hl) with old|new
    · exact old
    · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp new
      exact (ne (hs.2.1 hl na rfl)).elim
  have inside (s : Finset (CoreName k Y)) (a y : Y) (na : (c,a)∈s) (hy : meeting K s y) : y∈(E a).zone := by
    have hb : y∈B a := by simpa only [K,addCore_fresh] using hy (c,a) na
    exact ((buffer a).2 hb).2
  have cone (s : Finset (CoreName k Y)) (hs : P s) (a : Y) (na : (c,a)∈s) : coneCell A.names A.core c a s := by
    obtain ⟨y,hy⟩ := hs.2.2
    have zone := inside s a y na hy
    refine ⟨?_,hs.2.1,?_⟩
    · intro l hl
      by_cases eq : l=(c,a)
      · exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert_of_mem (only s hs a na l hl eq)
    · intro l hl ne
      have prev := only s hs a na l hl ne
      exact (E a).oldNames y zone l prev (oldK l prev ▸ hy l hl)
  let chosen (s : Finset (CoreName k Y)) (h : P s) :=
    if old : s⊆A.names then A.cells.map s (oldFace s h old)
    else (E (hasNew s h old).choose).maps.map s (cone s h _ (hasNew s h old).choose_spec)
  have kept (s : Finset (CoreName k Y)) (hs : P s) (old : s⊆A.names) :
      chosen s hs=A.cells.map s (oldFace s hs old) := dif_pos old
  have new (s : Finset (CoreName k Y)) (hs : P s) (a : Y) (na : (c,a)∈s) :
      chosen s hs=(E a).maps.map s (cone s hs a na) := by
    have ns : ¬s⊆A.names := fun old => early (c,a) (old na) rfl
    have eq : (c,(hasNew s hs ns).choose)=(c,a) := hs.2.1 (hasNew s hs ns).choose_spec na rfl
    have ae : (hasNew s hs ns).choose=a := congrArg Prod.snd eq
    let f (b : {b : Y // (c,b)∈s}) := (E b.val).maps.map s (cone s hs b.val b.property)
    simpa only [chosen,dif_neg ns] using congrArg f
      (show (⟨(hasNew s hs ns).choose,(hasNew s hs ns).choose_spec⟩ : {b : Y // (c,b)∈s})=⟨a,na⟩ from Subtype.ext ae)
  have compatible (s t : Finset (CoreName k Y)) (hs : P s) (ht : P t) (st : s⊆t)
      (w : face (colors coreColor s)) : chosen t ht (inclusion (colors_mono coreColor st) w)=chosen s hs w := by
    by_cases oldt : t⊆A.names
    · rw [kept t ht oldt,kept s hs (st.trans oldt)]
      exact A.cells.agree s t (oldFace s hs (st.trans oldt)) (oldFace t ht oldt) st w
    obtain ⟨a,na⟩ := hasNew t ht oldt
    have kt := cone t ht a na
    rw [new t ht a na]
    by_cases olds : s⊆A.names
    · have atA : atAnchor A.names A.core a s :=
        ⟨olds,hs.2.1,fun l hl => kt.2.2 l (st hl) (fun eq => early l (olds hl) (congrArg Prod.fst eq))⟩
      rw [kept s hs olds,← (E a).old s atA]
      exact (E a).maps.agree s t (anchor_to_cone c atA) kt st w
    · obtain ⟨b,nb⟩ := hasNew s hs olds
      have eq : (c,b)=(c,a) := ht.2.1 (st nb) na rfl
      have ba : b=a := congrArg Prod.snd eq
      subst b
      rw [new s hs a nb]
      exact (E a).maps.agree s t (cone s hs a nb) kt st w
  refine ⟨{
    names := L
    core := K
    closed := ?_
    earlier := ?_
    cover := ?_
    cells := ⟨chosen,compatible⟩
    good := ?_}⟩
  · intro l
    by_cases eq : l.1=c
    · simpa [K,addCore,eq] using (buffer l.2).1.isClosed
    · simpa [K,addCore,eq] using A.closed l
  · intro l hl
    rcases Finset.mem_union.mp hl with prev|now
    · exact Nat.lt_succ_of_lt (A.earlier l prev)
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp now
      exact Nat.lt_succ_self j
  · intro i hi y
    by_cases eq : i=c
    · subst i
      obtain ⟨a,ha,W,hW,hy,sub⟩ := cover y (mem_univ _)
      have fits : W⊆B a := fun v hv => sub ⟨mem_univ v,hv⟩
      refine ⟨(c,a),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩),rfl,?_⟩
      rw [show K (c,a)=B a from addCore_fresh a]
      exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hW.mem_nhds hy) fits)
    · have less : i.val<j := by
        have ne : i.val≠j := fun e => eq (Fin.ext e)
        omega
      obtain ⟨l,hl,same,good⟩ := A.cover i less y
      exact ⟨l,Finset.mem_union_left _ hl,same,(oldK l hl).symm ▸ good⟩
  · intro s hs y hy w
    by_cases old : s⊆A.names
    · change (y,chosen s hs w)∈O
      rw [kept s hs old]
      exact A.good s (oldFace s hs old) y (fun l hl => oldK l (old hl) ▸ hy l hl) w
    · obtain ⟨a,na⟩ := hasNew s hs old
      change (y,chosen s hs w)∈O
      rw [new s hs a na]
      exact (E a).good y (inside s a y na hy) s (cone s hs a na) w

/-- All colors have finite compact core covers and compatible maps on every
actual colorful intersection, constructed from the fiber fillings. -/
theorem all_cores (O : Set (Y×X)) (op : IsOpen O) (k : ℕ)
    (fill : ∀ y : Y,FillsFaces (Fin k) {x : X // (y,x)∈O}) : Nonempty (CoreStage O k k) := by
  have stages (j : ℕ) (bound : j≤k) : Nonempty (CoreStage O k j) := by
    induction j with
    | zero => exact ⟨start_cores O k⟩
    | succ j ih =>
      obtain ⟨A⟩ := ih (by omega)
      exact extend_cores op fill A (by omega)
  exact stages k le_rfl

#print axioms build_anchor_cone
#print axioms extend_cores
#print axioms all_cores

end CriticalEmbedding.Coefficients.ColorCarrier
