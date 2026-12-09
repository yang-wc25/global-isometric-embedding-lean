import CriticalEmbedding.Coefficients.CompactProjectiveRoots

/-! # Compatible simplices over intersecting material cores

Barycentric variables are indexed by colors. Cells are indexed by the actual
names of cores. Passing to a face therefore changes only support proofs, even
when different cores have the same color. A finite closed pasting argument
constructs each new boundary map from its already assigned proper faces.
-/

noncomputable section
open Set Function Filter
open scoped Classical BigOperators Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier

variable {ι J X Y : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Probability weights in the compact cube of colors. -/
abbrev Bary (ι : Type*) [Fintype ι] := {w : ι → unitInterval // ∑ i,(w i).val=1}

instance baryCompact : CompactSpace (Bary ι) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_subtype_val.comp (continuous_apply i))) continuous_const

def weight (w : Bary ι) (i : ι) := (w.val i).val

theorem weight_continuous (i : ι) : Continuous (fun w : Bary ι => weight w i) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)

def face (s : Finset ι) : Set (Bary ι) := {w | ∀ i∉s,weight w i=0}

theorem face_closed (s : Finset ι) : IsClosed (face s) := by
  change IsClosed {w : Bary ι | ∀ i,∀ _ : i∉s,weight w i=0}
  simp only [setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (weight_continuous i) continuous_const

instance faceCompact (s : Finset ι) : CompactSpace (face s) :=
  isCompact_iff_compactSpace.mp (face_closed s).isCompact

theorem face_mono {s t : Finset ι} (st : s⊆t) : face s ⊆ face t :=
  fun _ h i hi => h i (fun hs => hi (st hs))

def inclusion {s t : Finset ι} (st : s⊆t) : C(face s,face t) :=
  ⟨fun w => ⟨w.val,face_mono st w.property⟩,continuous_subtype_val.subtype_mk _⟩

def boundary (s : Finset ι) : Set (face s) := {w | ∃ i∈s,weight w.val i=0}

theorem boundary_closed (s : Finset ι) : IsClosed (boundary s) := by
  have eq : boundary s=⋃ i : s,{w : face s | weight w.val i.val=0} := by
    ext w
    constructor
    · rintro ⟨i,hi,h⟩
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,i.property,hi⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq ((weight_continuous i.val).comp continuous_subtype_val) continuous_const

instance boundaryCompact (s : Finset ι) : CompactSpace (boundary s) :=
  isCompact_iff_compactSpace.mp (boundary_closed s).isCompact

theorem boundary_of_strict {s t : Finset ι} (st : s⊂t) (w : face s) : inclusion st.le w∈boundary t := by
  obtain ⟨i,hit,nis⟩ := Finset.not_subset.mp st.not_ge
  exact ⟨i,hit,w.property i nis⟩

/-- Finite closed pasting with a genuine continuous map on each closed piece. -/
theorem paste_closed {A : Type*} [Fintype A] (U : A → Set Y) (closed : ∀ a,IsClosed (U a))
    (covers : ∀ y,∃ a,y∈U a) (f : ∀ a,C(U a,X))
    (agree : ∀ y a b (ha : y∈U a) (hb : y∈U b),f a ⟨y,ha⟩=f b ⟨y,hb⟩) :
    ∃ F : C(Y,X),∀ y a (h : y∈U a),F y=f a ⟨y,h⟩ := by
  classical
  let F (y : Y) := f (covers y).choose ⟨y,(covers y).choose_spec⟩
  have eq (y : Y) (a : A) (ha : y∈U a) : F y=f a ⟨y,ha⟩ := agree y _ _ _ ha
  have piece (a : A) : ContinuousOn F (U a) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have same : (U a).domRestrict F=f a := funext fun y => eq y.val a y.property
    rw [same]
    exact (f a).continuous
  have closedUnion (a : Finset A) : IsClosed (⋃ j∈a,U j) := by
    rw [show (⋃ j∈a,U j)=⋃ j : a,U j.val by ext y; simp]
    exact isClosed_iUnion_of_finite fun j => closed j.val
  have onUnion (a : Finset A) : ContinuousOn F (⋃ j∈a,U j) := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert j t _ ih =>
      rw [show (⋃ l∈insert j t,U l)=U j ∪ ⋃ l∈t,U l by ext y; simp]
      exact (piece j).union_of_isClosed ih (closed j) (closedUnion t)
  have whole : (⋃ j∈(Finset.univ : Finset A),U j)=univ := by
    ext y
    simp [covers y]
  exact ⟨⟨F,continuousOn_univ.mp (whole ▸ onUnion Finset.univ)⟩,eq⟩

/-- A cell name carries at most one core for each color. -/
def colorful (c : J → ι) (s : Finset J) := Set.InjOn c (s : Set J)

theorem colorful_mono {c : J → ι} {s t : Finset J} (ht : colorful c t) (sub : s⊆t) : colorful c s :=
  ht.mono sub

def colors (c : J → ι) (s : Finset J) := s.image c

theorem colors_mono (c : J → ι) {s t : Finset J} (h : s⊆t) : colors c s⊆colors c t := Finset.image_subset_image h

theorem colors_strict {c : J → ι} {s t : Finset J} (ht : colorful c t) (sub : s⊂t) :
    colors c s⊂colors c t := by
  apply lt_of_le_of_ne (colors_mono c sub.le)
  intro eq
  have hc : (colors c s).card=s.card := Finset.card_image_iff.mpr (colorful_mono ht sub.le)
  have hd : (colors c t).card=t.card := Finset.card_image_iff.mpr ht
  exact (ne_of_lt (Finset.card_lt_card sub)) (hc.symm.trans ((congrArg Finset.card eq).trans hd))

theorem colors_inter {c : J → ι} {s t T : Finset J} (hs : s⊆T) (ht : t⊆T) (inj : colorful c T) :
    colors c (s∩t)=colors c s∩colors c t := by
  ext i
  constructor
  · intro h
    exact Finset.mem_inter.mpr ⟨colors_mono c Finset.inter_subset_left h,colors_mono c Finset.inter_subset_right h⟩
  · intro h
    obtain ⟨l,hl,il⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).1
    obtain ⟨j,hj,ij⟩ := Finset.mem_image.mp (Finset.mem_inter.mp h).2
    obtain rfl := inj (hs hl) (ht hj) (il.trans ij.symm)
    exact Finset.mem_image.mpr ⟨l,Finset.mem_inter.mpr ⟨hl,hj⟩,il⟩

theorem face_inter {s t : Finset ι} {w : Bary ι} (hs : w∈face s) (ht : w∈face t) : w∈face (s∩t) := by
  intro i hi
  by_cases h : i∈s
  · exact ht i (fun h' => hi (Finset.mem_inter.mpr ⟨h,h'⟩))
  · exact hs i h

theorem nonempty_of_mem_face {s : Finset ι} {w : Bary ι} (h : w∈face s) : s.Nonempty := by
  by_contra ne
  have empty := Finset.not_nonempty_iff_eq_empty.mp ne
  have zero (i : ι) : (w.val i).val=0 := h i (by simp [empty])
  have one := w.property
  simp [zero] at one

/-- All proper faces of a colorful cell receive previously selected maps.
Their common restriction assembles a continuous boundary in the same fiber. -/
theorem paste_boundary (c : J → ι) (T : Finset J) (inj : colorful c T)
    (g : ∀ s : {s : Finset J // s⊂T},C(face (colors c s.val),X))
    (coherent : ∀ s t : {s : Finset J // s⊂T},∀ (st : s.val⊆t.val) (w : face (colors c s.val)),
      g t (inclusion (colors_mono c st) w)=g s w) :
    ∃ G : C(boundary (colors c T),X),∀ s : {s : Finset J // s⊂T},∀ w : face (colors c s.val),
      G ⟨inclusion (colors_mono c s.property.le) w,boundary_of_strict (colors_strict inj s.property) w⟩=g s w := by
  classical
  let S := {s : Finset J // s⊂T}
  let index (s : S) : T.powerset := ⟨s.val,Finset.mem_powerset.mpr s.property.le⟩
  letI : Fintype S := Fintype.ofInjective index
    (fun _ _ h => Subtype.ext (congrArg (fun u : T.powerset => u.val) h))
  let dom := boundary (colors c T)
  let U (s : S) : Set dom := {w | w.val.val∈face (colors c s.val)}
  have closed (s : S) : IsClosed (U s) := (face_closed _).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have all (w : dom) : ∃ s,w∈U s := by
    obtain ⟨i,hi,hzero⟩ := w.property
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    let s := T.erase j
    refine ⟨⟨s,Finset.erase_ssubset hj⟩,?_⟩
    intro i ni
    by_cases eq : i=c j
    · simpa only [eq] using hzero
    · apply w.val.property i
      intro inside
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp inside
      exact ni (Finset.mem_image.mpr ⟨l,Finset.mem_erase.mpr ⟨fun h => eq (congrArg c h),hl⟩,rfl⟩)
  let pt (s : S) (w : U s) : face (colors c s.val) := ⟨w.val.val.val,w.property⟩
  let fn (s : S) : C(U s,X) := (g s).comp ⟨pt s,
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨G,edge⟩ := paste_closed U closed all fn (by
    intro w s t hs ht
    let r : S := ⟨s.val∩t.val,lt_of_le_of_lt Finset.inter_subset_left s.property⟩
    have inside : w.val.val∈face (colors c r.val) := by
      rw [show colors c r.val=colors c s.val∩colors c t.val from colors_inter s.property.le t.property.le inj]
      exact face_inter hs ht
    let v : face (colors c r.val) := ⟨w.val.val,inside⟩
    exact (coherent r s Finset.inter_subset_left v).trans (coherent r t Finset.inter_subset_right v).symm)
  exact ⟨G,fun s w => edge _ s w.property⟩

/-- Face data for a family of actual named cores. Colors parameterize the
common barycentric variables. The assignments distinguish all actual names. -/
structure Family (c : J → ι) (P : Finset J → Prop) (X : Type*) [TopologicalSpace X] where
  map : ∀ s,P s → C(face (colors c s),X)
  agree : ∀ s t (hs : P s) (ht : P t) (st : s⊆t) (w : face (colors c s)),
    map t ht (inclusion (colors_mono c st) w)=map s hs w

def Family.restrict {c : J → ι} {P Q : Finset J → Prop} (A : Family c P X) (sub : ∀ s,Q s → P s) :
    Family c Q X where
  map s h := A.map s (sub s h)
  agree s t hs ht st w := A.agree s t _ _ st w

/-- The connectivity data used to fill a cell is restricted to its named
colors. At a single vertex its boundary is empty; at two vertices it is a
pair of points. -/
def FillsFaces (ι : Type*) [Fintype ι] [DecidableEq ι] (X : Type*) [TopologicalSpace X] :=
  ∀ s : Finset ι,∀ f : C(boundary s,X),∃ g : C(face s,X),∀ w : boundary s,g w.val=f w

/-- Advance the relative construction through one cardinality. All maps on
the previous skeleton are retained literally. -/
theorem extend_layer (c : J → ι) (P Q : Finset J → Prop) (inc : ∀ s,P s → Q s)
    (down : ∀ s t,s⊆t → P t → P s) (colored : ∀ s,Q s → colorful c s)
    (ready : ∀ s,Q s → ¬P s → ∀ t,t⊂s → P t) (fill : FillsFaces ι X) (old : Family c P X) :
    ∃ A : Family c Q X,∀ s (h : P s),A.map s (inc s h)=old.map s h := by
  classical
  have newCell (t : Finset J) (ht : Q t) (nt : ¬P t) :
      ∃ g : C(face (colors c t),X),∀ s (st : s⊂t) (w : face (colors c s)),
        g (inclusion (colors_mono c st.le) w)=old.map s (ready t ht nt s st) w := by
    let sides (s : {s : Finset J // s⊂t}) := old.map s.val (ready t ht nt s.val s.property)
    obtain ⟨G,hG⟩ := paste_boundary c t (colored t ht) sides
      (fun s r sr w => old.agree s.val r.val _ _ sr w)
    obtain ⟨g,hg⟩ := fill (colors c t) G
    refine ⟨g,fun s st w => ?_⟩
    let u := inclusion (colors_mono c st.le) w
    have hu : u∈boundary (colors c t) := boundary_of_strict (colors_strict (colored t ht) st) w
    exact (hg ⟨u,hu⟩).trans (hG ⟨s,st⟩ w)
  let g (s : Finset J) (h : Q s) := if hs : P s then old.map s hs else (newCell s h hs).choose
  have prev (s : Finset J) (hs : P s) (h : Q s) : g s h=old.map s hs := dif_pos hs
  refine ⟨⟨g,?_⟩,fun s hs => prev s hs (inc s hs)⟩
  intro s t hs ht st w
  by_cases eq : s=t
  · subst t
    rfl
  by_cases h : P t
  · rw [prev t h ht,prev s (down s t st h) hs]
    exact old.agree s t (down s t st h) h st w
  · have proper : s⊂t := lt_of_le_of_ne st eq
    rw [show g t ht=(newCell t ht h).choose from dif_neg h,prev s (ready t ht h s proper) hs]
    exact (newCell t ht h).choose_spec s proper w

/-- Fill an entire finite-dimensional colorful complex relative to a given
subcomplex. There are no assumptions on extensions over intermediate cells. -/
theorem extend_complex (c : J → ι) (P V : Finset J → Prop) (inc : ∀ s,P s → V s)
    (oldDown : ∀ s t,s⊆t → P t → P s) (down : ∀ s t,s⊆t → V t → V s)
    (color : ∀ s,V s → colorful c s) (fill : FillsFaces ι X) (old : Family c P X) :
    ∃ A : Family c V X,∀ s (h : P s),A.map s (inc s h)=old.map s h := by
  classical
  let layer (n : ℕ) (s : Finset J) := P s ∨ V s ∧ s.card<n
  have layers (n : ℕ) : ∃ A : Family c (layer n) X,∀ s (h : P s),A.map s (Or.inl h)=old.map s h := by
    induction n with
    | zero =>
      have back (s : Finset J) : layer 0 s → P s := fun h => h.elim id (fun p => (Nat.not_lt_zero _ p.2).elim)
      exact ⟨old.restrict back,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨A,kept⟩ := ih
      have step (s : Finset J) : layer n s → layer (n+1) s := fun h =>
        h.elim Or.inl (fun p => Or.inr ⟨p.1,Nat.lt_succ_of_lt p.2⟩)
      have sub (s t : Finset J) (st : s⊆t) : layer n t → layer n s := fun h =>
        h.elim (fun p => Or.inl (oldDown s t st p)) (fun p =>
          Or.inr ⟨down s t st p.1,lt_of_le_of_lt (Finset.card_le_card st) p.2⟩)
      have live (s : Finset J) : layer (n+1) s → V s := fun h => h.elim (inc s) And.left
      have paid (s : Finset J) (hs : layer (n+1) s) (ns : ¬layer n s) (t : Finset J) (ts : t⊂s) : layer n t := by
        rcases hs with h|⟨h,fee⟩
        · exact (ns (Or.inl h)).elim
        · have less := Finset.card_lt_card ts
          exact Or.inr ⟨down t s ts.le h,by omega⟩
      obtain ⟨B,eq⟩ := extend_layer c (layer n) (layer (n+1)) step sub
        (fun s h => color s (live s h)) paid fill A
      exact ⟨B,fun s h => (eq s (Or.inl h)).trans (kept s h)⟩
  obtain ⟨A,kept⟩ := layers (Fintype.card ι+1)
  have full (s : Finset J) (h : V s) : layer (Fintype.card ι+1) s := by
    have eq : (colors c s).card=s.card := Finset.card_image_iff.mpr (color s h)
    have bound := Finset.card_le_univ (colors c s)
    exact Or.inr ⟨h,by omega⟩
  exact ⟨A.restrict full,fun s h => kept s h⟩

/-- A finite set of filled compact simplices stays in each nearby fiber of
an open relation. Nonincident old cores can be removed in this same step. -/
theorem common_cone_neighborhood {L : Type*} [Fintype L] {D : L → Type*}
    [∀ l,TopologicalSpace (D l)] [∀ l,CompactSpace (D l)]
    (O : Set (Y×X)) (op : IsOpen O) (y : Y) (f : ∀ l,C(D l,X)) (good : ∀ l u,(y,f l u)∈O)
    {A : Type*} [Fintype A] (K : A → Set Y) (cl : ∀ a,IsClosed (K a)) :
    ∃ V : Set Y,IsOpen V ∧ y∈V ∧ (∀ v∈V,∀ l u,(v,f l u)∈O) ∧
      ∀ v∈V,∀ a,v∈K a → y∈K a := by
  have keep (l : L) : ∀ᶠ v in 𝓝 y,∀ u : D l,(v,f l u)∈O := by
    apply FlagStarRows.compact_mark_eventually y (fun p : Y × D l => (p.1,f l p.2) ∈ O)
    intro u
    exact (op.preimage (continuous_fst.prodMk ((f l).continuous.comp continuous_snd))).mem_nhds (good l u)
  have miss (a : A) : ∀ᶠ v in 𝓝 y,v∈K a → y∈K a := by
    by_cases inside : y∈K a
    · exact Filter.Eventually.of_forall fun _ _ => inside
    · filter_upwards [(cl a).isOpen_compl.mem_nhds inside] with v away hv
      exact (away hv).elim
  obtain ⟨V,hV,hvo,hy⟩ := mem_nhds_iff.mp ((Filter.eventually_all.mpr keep).and (Filter.eventually_all.mpr miss))
  exact ⟨V,hvo,hy,fun _ h => (hV h).1,fun _ h => (hV h).2⟩

#print axioms paste_closed
#print axioms paste_boundary
#print axioms extend_complex
#print axioms common_cone_neighborhood

end CriticalEmbedding.Coefficients.ColorCarrier
