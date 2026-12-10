import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Local sections through the chosen coordinates of a physical mark.
The pulse chart uses sine. At either end of the closed slab the section
is continuous as a map from the slab with its relative topology. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Topology
open scoped Classical Topology

section Sections

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous local right inverse through the specified point in
the source, retaining that particular lift of the marked point. -/
def LocalMarkSectionAt (p : X → Y) (a : X) : Prop :=
  ∃ l : Y → X,ContinuousAt l (p a) ∧ l (p a)=a ∧ ∀ᶠ y in 𝓝 (p a),p (l y)=y

theorem LocalMarkSectionAt.comp {p : X → Y} {q : Y → Z} {a : X}
    (hq : LocalMarkSectionAt q (p a)) (hp : LocalMarkSectionAt p a) : LocalMarkSectionAt (q ∘ p) a := by
  obtain ⟨s,cs,hs,es⟩ := hp
  obtain ⟨t,ct,ht,et⟩ := hq
  have cv : Tendsto t (𝓝 (q (p a))) (𝓝 (p a)) := by
    change Tendsto t (𝓝 (q (p a))) (𝓝 (t (q (p a)))) at ct
    simpa only [ht] using ct
  have cs' : ContinuousAt s (t (q (p a))) := by rw [ht]; exact cs
  refine ⟨s ∘ t,cs'.comp ct,by change s (t (q (p a)))=a; rw [ht,hs],?_⟩
  filter_upwards [cv.eventually es,et] with y hy hq
  change q (p (s (t y)))=y
  rw [hy,hq]

theorem LocalMarkSectionAt.image_mem_nhds {p : X → Y} {a : X} (h : LocalMarkSectionAt p a)
    {V : Set X} (hV : V∈𝓝 a) : p '' V∈𝓝 (p a) := by
  obtain ⟨s,cs,hs,eq⟩ := h
  have cv : Tendsto s (𝓝 (p a)) (𝓝 a) := by
    change Tendsto s (𝓝 (p a)) (𝓝 (s (p a))) at cs
    simpa only [hs] using cs
  filter_upwards [cv hV,eq] with y hy hsy
  exact ⟨s y,hy,hsy⟩

theorem LocalMarkSectionAt.prod {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y']
    {p : X → Y} {q : X' → Y'} {a : X} {a' : X'} (hp : LocalMarkSectionAt p a)
    (hq : LocalMarkSectionAt q a') : LocalMarkSectionAt (Prod.map p q) (a,a') := by
  obtain ⟨s,cs,hs,es⟩ := hp
  obtain ⟨t,ct,ht,et⟩ := hq
  refine ⟨Prod.map s t,(cs.comp_of_eq (x := (p a,q a')) continuousAt_fst rfl).prodMk
    (ct.comp_of_eq (x := (p a,q a')) continuousAt_snd rfl),Prod.ext hs ht,?_⟩
  have left : Tendsto (Prod.fst : Y×Y' → Y) (𝓝 (p a,q a')) (𝓝 (p a)) := continuousAt_fst
  have right : Tendsto (Prod.snd : Y×Y' → Y') (𝓝 (p a,q a')) (𝓝 (q a')) := continuousAt_snd
  filter_upwards [left.eventually es,right.eventually et] with y hy hy'
  exact Prod.ext hy hy'

/-- Source neighborhoods of the elected lifts give a finite genuine
open cover of a compact set of physical points. The source types may
vary with the chart, so no global trivialization is required. -/
theorem compact_section_cover {«ι» : Type*} {Z : «ι» → Type*}
    [∀ i,TopologicalSpace (Z i)] (p : ∀ i,Z i → Y) (center : ∀ i,Z i)
    (U : ∀ i,Set (Z i)) (sections : ∀ i,LocalMarkSectionAt (p i) (center i))
    («near» : ∀ i,U i∈𝓝 (center i)) (K : Set Y) (compact : IsCompact K)
    (covered : ∀ y∈K,∃ i,p i (center i)=y) :
    ∃ (s : Finset «ι») (V : «ι» → Set Y),
      (∀ i,IsOpen (V i) ∧ p i (center i)∈V i ∧ V i⊆p i '' U i) ∧
      K⊆⋃ i∈s,V i := by
  classical
  have chooseOpen (i : «ι») : ∃ W : Set Y,
      IsOpen W ∧ p i (center i)∈W ∧ W⊆p i '' U i := by
    obtain ⟨W,inside,op,point⟩ := mem_nhds_iff.mp ((sections i).image_mem_nhds («near» i))
    exact ⟨W,op,point,inside⟩
  choose V data using chooseOpen
  have cover : K⊆⋃ i,V i := by
    intro y hy
    obtain ⟨i,eq⟩ := covered y hy
    exact mem_iUnion.mpr ⟨i,eq ▸ (data i).2.1⟩
  obtain ⟨s,finiteCover⟩ := compact.elim_finite_subcover V (fun i => (data i).1) cover
  exact ⟨s,V,data,finiteCover⟩

/-- All the original tests on a source window pass to every point of
its physical neighborhood, using an actual preimage in that same
window. The finite selection keeps the original chart index. -/
theorem compact_section_predicate_cover {«ι» : Type*} {Z : «ι» → Type*}
    [∀ i,TopologicalSpace (Z i)] (p : ∀ i,Z i → Y) (center : ∀ i,Z i)
    (U : ∀ i,Set (Z i)) (sections : ∀ i,LocalMarkSectionAt (p i) (center i))
    («near» : ∀ i,U i∈𝓝 (center i)) (K : Set Y) (compact : IsCompact K)
    (covered : ∀ y∈K,∃ i,p i (center i)=y)
    (test : «ι» → Y → Prop) (passes : ∀ i x,x∈U i → test i (p i x)) :
    ∃ (s : Finset «ι») (V : «ι» → Set Y),
      (∀ i,IsOpen (V i) ∧ p i (center i)∈V i ∧ V i⊆p i '' U i) ∧
      (∀ i y,y∈V i → test i y) ∧ K⊆⋃ i∈s,V i := by
  obtain ⟨s,V,data,cover⟩ := compact_section_cover p center U sections «near» K compact covered
  refine ⟨s,V,data,?_,cover⟩
  intro i y hy
  obtain ⟨x,hx,rfl⟩ := (data i).2.2 hy
  exact passes i x hx

/-- A finite selection of positive local floors has one positive
floor, including when the physical compact set is empty. -/
theorem finite_marked_floor {«ι» : Type*} (s : Finset «ι») (price : «ι» → ℝ)
    (positive : ∀ i∈s,0<price i) :
    ∃ κ : ℝ,0<κ ∧ ∀ i∈s,κ≤price i := by
  classical
  revert positive
  induction s using Finset.induction_on with
  | empty =>
      intro positive
      exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s outside ih =>
      intro positive
      obtain ⟨κ,pos,bound⟩ := ih
        (fun j hj => positive j (Finset.mem_insert_of_mem hj))
      refine ⟨min (price i) κ,lt_min (positive i (Finset.mem_insert_self _ _)) pos,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (bound j hj)

end Sections

local notation "Pulse" => Icc (0:ℝ) 1

def chartPulseAt (t : ℝ) : Pulse :=
  ⟨(1+Real.sin t)/2,by constructor <;> linarith [Real.neg_one_le_sin t,Real.sin_le_one t]⟩

/-- The two branches agree with the selected real lift at its center.
Choosing the sign of the cosine also works at its zeros. -/
def chartPulseLift (t : ℝ) (p : Pulse) : ℝ :=
  let shift := Real.arcsin (2*(p:ℝ)-1)-Real.arcsin (Real.sin t)
  if 0≤Real.cos t then t+shift else t-shift

theorem chartPulseLift_continuous (t : ℝ) : Continuous (chartPulseLift t) := by
  unfold chartPulseLift
  split <;> fun_prop

theorem chartPulseLift_center (t : ℝ) : chartPulseLift t (chartPulseAt t)=t := by
  have h : 2*((chartPulseAt t:Pulse):ℝ)-1=Real.sin t := by change 2*((1+Real.sin t)/2)-1=_; ring
  simp only [chartPulseLift,h,sub_self,add_zero,sub_zero,ite_self]

theorem chartPulseAt_lift (t : ℝ) (p : Pulse) : chartPulseAt (chartPulseLift t p)=p := by
  let a := Real.arcsin (2*(p:ℝ)-1)
  let b := Real.arcsin (Real.sin t)
  have sa : Real.sin a=2*(p:ℝ)-1 :=
    Real.sin_arcsin (by linarith [p.property.1]) (by linarith [p.property.2])
  have sb : Real.sin b=Real.sin t := Real.sin_arcsin (Real.neg_one_le_sin t) (Real.sin_le_one t)
  have cb : Real.cos b=|Real.cos t| := by
    change Real.cos (Real.arcsin (Real.sin t))=_
    rw [Real.cos_arcsin,show 1-Real.sin t^2=Real.cos t^2 by linarith [Real.sin_sq_add_cos_sq t],Real.sqrt_sq_eq_abs]
  have sum : Real.sin t * Real.cos (a-b) + Real.cos b * Real.sin (a-b)=Real.sin a := by
    calc
      _ = Real.sin (b+(a-b)) := by rw [Real.sin_add,sb]
      _ = Real.sin a := congrArg Real.sin (by ring)
  have val : Real.sin (chartPulseLift t p)=Real.sin a := by
    by_cases h : 0≤Real.cos t
    · change Real.sin (if 0≤Real.cos t then t+(a-b) else t-(a-b))=_
      rw [if_pos h,Real.sin_add]
      rw [cb,abs_of_nonneg h] at sum
      exact sum
    · change Real.sin (if 0≤Real.cos t then t+(a-b) else t-(a-b))=_
      rw [if_neg h,Real.sin_sub]
      rw [cb,abs_of_neg (lt_of_not_ge h)] at sum
      linarith
  apply Subtype.ext
  change (1+Real.sin (chartPulseLift t p))/2=(p:ℝ)
  rw [val,sa]
  ring

theorem chartPulseAt_has_section (t : ℝ) : LocalMarkSectionAt chartPulseAt t :=
  ⟨chartPulseLift t,(chartPulseLift_continuous t).continuousAt,chartPulseLift_center t,
    Filter.Eventually.of_forall (chartPulseAt_lift t)⟩

/-- A material point chart, a real pulse parameter and an angular
chart give a local section at every admitted coordinate triple. -/
theorem inverse_charts_pulse_section {M T E H : Type*} [TopologicalSpace M] [TopologicalSpace T]
    [TopologicalSpace E] [TopologicalSpace H] (e : OpenPartialHomeomorph M E) (g : OpenPartialHomeomorph T H)
    (x : E×(ℝ×H)) (hx : x.1∈e.target) (hy : x.2.2∈g.target) :
    LocalMarkSectionAt (fun v : E×(ℝ×H) => ((e.symm v.1,chartPulseAt v.2.1),g.symm v.2.2)) x := by
  let m := e.symm x.1
  let t := g.symm x.2.2
  let p := chartPulseAt x.2.1
  let A := (M×Pulse)×T
  let lift (v : A) := (e v.1.1,(chartPulseLift x.2.1 v.1.2,g v.2))
  have em : m∈e.source := e.map_target hx
  have gt : t∈g.source := g.map_target hy
  have fp : Continuous (fun v : A => v.1.1) := continuous_fst.comp continuous_fst
  have sp : Continuous (fun v : A => v.1.2) := continuous_snd.comp continuous_fst
  have ce : ContinuousAt e m := e.continuousOn.continuousAt (e.open_source.mem_nhds em)
  have cg : ContinuousAt g t := g.continuousOn.continuousAt (g.open_source.mem_nhds gt)
  refine ⟨lift,(ce.comp_of_eq (x := ((m,p),t)) fp.continuousAt rfl).prodMk
    (((chartPulseLift_continuous x.2.1).comp sp).continuousAt.prodMk
    (cg.comp_of_eq (x := ((m,p),t)) continuousAt_snd rfl)),Prod.ext (e.right_inv hx) (Prod.ext (chartPulseLift_center _) (g.right_inv hy)),?_⟩
  have left : Tendsto (fun v : A => v.1.1) (𝓝 ((m,p),t)) (𝓝 m) := fp.continuousAt
  have right : Tendsto (Prod.snd : A → T) (𝓝 ((m,p),t)) (𝓝 t) := continuousAt_snd
  filter_upwards [left (e.open_source.mem_nhds em),right (g.open_source.mem_nhds gt)] with v hv he
  exact Prod.ext (Prod.ext (e.left_inv hv) (chartPulseAt_lift _ _)) (g.left_inv he)

/-- The affine pulse entering the material mark, written before the spray
is constructed. This has the same underlying function as `sprayPulse`. -/
abbrev affineMarkPulse (lo hi : ℝ) (ord : lo≤hi) (t : Pulse) : Icc lo hi :=
  ⟨lo+(hi-lo)*(t:ℝ),by
    have a := mul_nonneg (sub_nonneg.mpr ord) t.property.1
    have b := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr ord)
    constructor <;> linarith⟩

section Physical

variable {M A : Type*} [TopologicalSpace M] [TopologicalSpace A] {lo hi : ℝ}

/-- Through any chosen normalized time of the constant interval take
the constant section. For a positive interval the affine inverse takes
both physical endpoints to their original normalized values. -/
theorem sprayPulse_section (ord : lo≤hi) (t : Pulse) : LocalMarkSectionAt (affineMarkPulse lo hi ord) t := by
  rcases lt_or_eq_of_le ord with wide | rfl
  · let l (p : Icc lo hi) : Pulse := ⟨(p.val-lo)/(hi-lo),by
      constructor
      · exact div_nonneg (sub_nonneg.mpr p.property.1) (sub_nonneg.mpr wide.le)
      · exact (div_le_one (sub_pos.mpr wide)).mpr (sub_le_sub_right p.property.2 _)⟩
    have cl : Continuous l := by unfold l; fun_prop
    have recover (p : Icc lo hi) : affineMarkPulse lo hi ord (l p)=p := by
      apply Subtype.ext
      change lo+(hi-lo)*((p.val-lo)/(hi-lo))=p.val
      field_simp [(sub_pos.mpr wide).ne'] <;> ring
    refine ⟨l,cl.continuousAt,?_,Filter.Eventually.of_forall recover⟩
    apply Subtype.ext
    change (lo+(hi-lo)*(t:ℝ)-lo)/(hi-lo)=(t:ℝ)
    field_simp [(sub_pos.mpr wide).ne'] <;> ring
  · refine ⟨fun _ => t,continuousAt_const,rfl,Filter.Eventually.of_forall fun p => ?_⟩
    apply Subtype.ext
    change lo+(lo-lo)*(t:ℝ)=p.val
    have eq := le_antisymm p.property.2 p.property.1
    simp only [sub_self,zero_mul,add_zero,eq]

theorem original_pulse_mark_section (ord : lo≤hi) (v : (M×Pulse)×A) :
    LocalMarkSectionAt (fun y : (M×Pulse)×A => (y.1.1,y.2,affineMarkPulse lo hi ord y.1.2)) v := by
  obtain ⟨s,cont,base,undo⟩ := sprayPulse_section ord v.1.2
  let k := (v.1.1,v.2,affineMarkPulse lo hi ord v.1.2)
  let pick (y : M×A×Icc lo hi) := ((y.1,s y.2.2),y.2.1)
  have last : Continuous (fun y : M×A×Icc lo hi => y.2.2) := continuous_snd.comp continuous_snd
  have mid : Continuous (fun y : M×A×Icc lo hi => y.2.1) := continuous_fst.comp continuous_snd
  refine ⟨pick,(continuousAt_fst.prodMk (cont.comp_of_eq (x := k) last.continuousAt rfl)).prodMk mid.continuousAt,
    Prod.ext (Prod.ext rfl base) rfl,?_⟩
  have tl : Tendsto (fun y : M×A×Icc lo hi => y.2.2) (𝓝 k) (𝓝 (affineMarkPulse lo hi ord v.1.2)) := last.continuousAt
  filter_upwards [tl.eventually undo] with y hy
  exact Prod.ext rfl (Prod.ext rfl hy)

end Physical

#print axioms inverse_charts_pulse_section
#print axioms original_pulse_mark_section

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
