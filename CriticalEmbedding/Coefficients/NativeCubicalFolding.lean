import CriticalEmbedding.Coefficients.NativeCubicalDiskClasses
import Mathlib.Topology.Order.ProjIcc

/-! # Folding two adjacent axes of a cubical singular cell

The bottom and top edges shrink to opposite vertices. The other edges
traverse left then top, and bottom then right. Throughout the homotopy
the square boundary stays in the boundary. All passive coordinates are
fixed. The resulting identities are equalities in the actual absolute
homotopy group of the target, including when the target is a path fiber. -/

noncomputable section
open Set Function
open scoped Classical Topology

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks

namespace SquareFold

abbrev Ivl := unitInterval
abbrev Sq := Ivl × Ivl

def clamp (x : ℝ) : Ivl := Set.projIcc 0 1 zero_le_one x

theorem clamp_low {x : ℝ} (h : x≤0) : clamp x=0 := Set.projIcc_of_le_left zero_le_one h
theorem clamp_high {x : ℝ} (h : 1≤x) : clamp x=1 := Set.projIcc_of_right_le zero_le_one h
@[simp] theorem clamp_coe (v : Ivl) : clamp (v:ℝ)=v := Set.projIcc_val zero_le_one v
theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))

def mix (u a b : Ivl) : Ivl :=
  ⟨(1-(u:ℝ))*(a:ℝ)+(u:ℝ)*(b:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) a.property.1) (mul_nonneg u.property.1 b.property.1)
    · nlinarith only [mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr u.property.2),
        mul_le_mul_of_nonneg_left b.property.2 u.property.1]⟩

@[simp] theorem mix_zero (a b : Ivl) : mix 0 a b=a := Subtype.ext (by simp [mix])
@[simp] theorem mix_one (a b : Ivl) : mix 1 a b=b := Subtype.ext (by simp [mix])
@[simp] theorem mix_self (u a : Ivl) : mix u a a=a := Subtype.ext (by dsimp [mix]; ring)
@[simp] theorem mix_axis (u : Ivl) : mix u 0 1=u := Subtype.ext (by simp [mix])

theorem continuous_mix : Continuous (fun p : Ivl × Sq => mix p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Ivl × Sq => (1-(p.1:ℝ))*(p.2.1:ℝ)+(p.1:ℝ)*(p.2.2:ℝ))
  fun_prop

def leftRun (s v : Ivl) : ℝ := (1+(s:ℝ))*(v:ℝ)
def rightRun (s v : Ivl) : ℝ := (1-(s:ℝ))+leftRun s v

def square (s : Ivl) (p : Sq) : Sq :=
  (mix p.1 (clamp (leftRun s p.2-1)) (clamp (rightRun s p.2)),
   mix p.1 (clamp (leftRun s p.2)) (clamp (rightRun s p.2-1)))

theorem continuous_square : Continuous (fun z : Ivl × Sq => square z.1 z.2) := by
  have first : Continuous (fun z : Ivl × Sq => z.2.1) := by fun_prop
  have mixed (a b : Ivl × Sq → ℝ) (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun z : Ivl × Sq => mix z.2.1 (clamp (a z)) (clamp (b z))) :=
    continuous_mix.comp' (first.prodMk ((continuous_clamp.comp' ha).prodMk (continuous_clamp.comp' hb)))
  unfold square
  apply Continuous.prodMk
  · apply mixed <;> dsimp only [rightRun,leftRun] <;> fun_prop
  · apply mixed <;> dsimp only [rightRun,leftRun] <;> fun_prop

@[simp] theorem square_zero (p : Sq) : square 0 p=p := by
  rcases p with ⟨u,v⟩
  have L : leftRun 0 v=(v:ℝ) := by simp [leftRun]
  have R : rightRun 0 v=1+(v:ℝ) := by simp [rightRun,L]
  have R' : rightRun 0 v-1=(v:ℝ) := by rw [R]; ring
  simp only [square,R',L,R,show 1+(v:ℝ)-1=(v:ℝ) by ring,clamp_low (show (v:ℝ)-1≤0 by linarith [v.property.2]),
    clamp_high (show 1≤1+(v:ℝ) by linarith [v.property.1]),clamp_coe,mix_axis,mix_self]

def EndOf (t : Ivl) : Prop := t=0 ∨ t=1
def OnEdge (p : Sq) : Prop := EndOf p.1 ∨ EndOf p.2

theorem square_edge (s : Ivl) {p : Sq} (edge : OnEdge p) : OnEdge (square s p) := by
  rcases p with ⟨u,v⟩
  rcases edge with (rfl|rfl)|(rfl|rfl)
  · by_cases a : leftRun s v≤1
    · exact Or.inl (Or.inl ((mix_zero _ _).trans (clamp_low (by linarith))))
    · exact Or.inr (Or.inr ((mix_zero _ _).trans (clamp_high (le_of_not_ge a))))
  · by_cases a : rightRun s v≤1
    · exact Or.inr (Or.inl ((mix_one _ _).trans (clamp_low (by linarith))))
    · exact Or.inl (Or.inr ((mix_one _ _).trans (clamp_high (le_of_not_ge a))))
  · refine Or.inr (Or.inl ?_)
    change mix u (clamp (leftRun s 0)) (clamp (rightRun s 0-1))=0
    rw [clamp_low (show leftRun s 0≤0 by simp [leftRun]),
      clamp_low (show rightRun s 0-1≤0 by simp [rightRun,leftRun] <;> linarith [s.property.1]),mix_self]
  · refine Or.inr (Or.inr ?_)
    change mix u (clamp (leftRun s 1)) (clamp (rightRun s 1-1))=1
    rw [clamp_high (show 1≤leftRun s 1 by simpa [leftRun] using s.property.1),
      clamp_high (show 1≤rightRun s 1-1 by dsimp [rightRun,leftRun]; norm_num <;> linarith),mix_self]

theorem square_one_left (v : Ivl) :
    square 1 (0,v)=(clamp (2*(v:ℝ)-1),clamp (2*(v:ℝ))) := by
  have a : leftRun 1 v=2*(v:ℝ) := by norm_num [leftRun]
  have b : rightRun 1 v=2*(v:ℝ) := by simp [rightRun,a]
  simp [square,a,b]

theorem square_one_right (v : Ivl) :
    square 1 (1,v)=(clamp (2*(v:ℝ)),clamp (2*(v:ℝ)-1)) := by
  have a : leftRun 1 v=2*(v:ℝ) := by norm_num [leftRun]
  have b : rightRun 1 v=2*(v:ℝ) := by simp [rightRun,a]
  simp [square,a,b]

@[simp] theorem square_one_bottom (u : Ivl) : square 1 (u,0)=(0,0) := by
  have a : leftRun 1 0=0 := by norm_num [leftRun]
  have b : rightRun 1 0=0 := by norm_num [rightRun,a]
  simp only [square,a,b,clamp_low (show (0:ℝ)-1≤0 by norm_num),clamp_low le_rfl,mix_self]

@[simp] theorem square_one_top (u : Ivl) : square 1 (u,1)=(1,1) := by
  have a : leftRun 1 1=2 := by norm_num [leftRun]
  have b : rightRun 1 1=2 := by norm_num [rightRun,a]
  simp only [square,a,b,clamp_high (show (1:ℝ)≤2-1 by norm_num),clamp_high (show (1:ℝ)≤2 by norm_num),mix_self]

inductive Side | left | top | bottom | right

def point : Side → Ivl → Sq
  | .left,t => (0,t)
  | .top,t => (t,1)
  | .bottom,t => (t,0)
  | .right,t => (1,t)

theorem continuous_point (s : Side) : Continuous (point s) := by
  cases s <;> first | exact continuous_const.prodMk continuous_id | exact continuous_id.prodMk continuous_const

theorem point_edge (s : Side) (t : Ivl) : OnEdge (point s t) := by
  cases s <;> simp [OnEdge,EndOf,point]

theorem point_corner (s : Side) (t : Ivl) (h : EndOf t) :
    EndOf (point s t).1 ∧ EndOf (point s t).2 := by
  cases s <;> rcases h with rfl|rfl <;> simp [point,EndOf]

variable {R X : Type*} [TopologicalSpace X] {b : X}

abbrev Body (R : Type*) := Sq × (R → Ivl)
abbrev Cell (R X : Type*) [TopologicalSpace X] := C(Body R,X)

def Foldable (f : Cell R X) (b : X) : Prop :=
  (∀ (p : Sq),EndOf p.1 → EndOf p.2 → ∀ w,f (p,w)=b) ∧
  ∀ (p : Sq),OnEdge p → ∀ w∈Cube.boundary R,f (p,w)=b

def folded (f : Cell R X) : Cell R X := f.comp ⟨fun p => (square 1 p.1,p.2),
  (continuous_square.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd⟩

theorem folded_ok (f : Cell R X) (h : Foldable f b) : Foldable (folded f) b := by
  constructor
  · rintro ⟨u,v⟩ _ (rfl|rfl) w
    · change f (square 1 (u,0),w)=b
      rw [square_one_bottom]
      exact h.1 _ (Or.inl rfl) (Or.inl rfl) _
    · change f (square 1 (u,1),w)=b
      rw [square_one_top]
      exact h.1 _ (Or.inr rfl) (Or.inr rfl) _
  · exact fun p edge w hw => h.2 _ (square_edge _ edge) w hw

def edgeLoop (f : Cell R X) (h : Foldable f b) (s : Side) : GenLoop (Option R) X b :=
  ⟨⟨fun u => f (point s (u none),fun i => u (some i)),f.continuous.comp
      (((continuous_point s).comp (continuous_apply none)).prodMk (continuous_pi fun i => continuous_apply (some i)))⟩,by
    rintro u ⟨i,hi⟩
    cases i with
    | none => exact h.1 _ (point_corner s _ hi).1 (point_corner s _ hi).2 _
    | some j => exact h.2 _ (point_edge s _) _ ⟨j,hi⟩⟩

def edgeClass (f : Cell R X) (h : Foldable f b) (s : Side) : HomotopyGroup (Option R) X b :=
  ⟦edgeLoop f h s⟧

private theorem cut_word (f : Cell R X) (h : Foldable f b) (s a c : Side)
    (start : ∀ t : Ivl,(t:ℝ)≤1/2 → square 1 (point s t)=point a (clamp (2*(t:ℝ))))
    (finish : ∀ t : Ivl,1/2<(t:ℝ) → square 1 (point s t)=point c (clamp (2*(t:ℝ)-1))) :
    edgeClass (folded f) (folded_ok f h) s=edgeClass f h c * edgeClass f h a := by
  classical
  have word : edgeClass f h c * edgeClass f h a =
      (⟦GenLoop.transAt (none : Option R) (edgeLoop f h a) (edgeLoop f h c)⟧ :
        HomotopyGroup (Option R) X b) :=
    HomotopyGroup.mul_spec (i := (none : Option R)) (p := edgeLoop f h c) (q := edgeLoop f h a)
  refine Eq.trans ?_ word.symm
  refine congrArg (fun q : GenLoop (Option R) X b => (⟦q⟧ : HomotopyGroup (Option R) X b))
    (GenLoop.ext (edgeLoop (folded f) (folded_ok f h) s)
      (GenLoop.transAt (none : Option R) (edgeLoop f h a) (edgeLoop f h c)) ?_)
  intro u
  change f (square 1 (point s (u none)),fun j => u (some j)) =
    if (u none:ℝ)≤1/2 then
      f (point a (Function.update u none (clamp (2*(u none:ℝ))) none),
        fun i => Function.update u none (clamp (2*(u none:ℝ))) (some i))
    else
      f (point c (Function.update u none (clamp (2*(u none:ℝ)-1)) none),
        fun i => Function.update u none (clamp (2*(u none:ℝ)-1)) (some i))
  have unchanged (v : Ivl) (i : R) : Function.update u none v (some i)=u (some i) :=
    Function.update_of_ne (by simp) _ _
  split_ifs with early
  · rw [start _ early]
    simp only [Function.update_self,unchanged]
  · rw [finish _ (lt_of_not_ge early)]
    simp only [Function.update_self,unchanged]

theorem folded_left_class (f : Cell R X) (h : Foldable f b) :
    edgeClass (folded f) (folded_ok f h) .left=edgeClass f h .top * edgeClass f h .left := by
  apply cut_word
  · intro t early
    rw [show point .left t=(0,t) from rfl,square_one_left,clamp_low (show 2*(t:ℝ)-1≤0 by linarith)]
    rfl
  · intro t late
    rw [show point .left t=(0,t) from rfl,square_one_left,clamp_high (show 1≤2*(t:ℝ) by linarith)]
    rfl

theorem folded_right_class (f : Cell R X) (h : Foldable f b) :
    edgeClass (folded f) (folded_ok f h) .right=edgeClass f h .right * edgeClass f h .bottom := by
  apply cut_word
  · intro t early
    rw [show point .right t=(1,t) from rfl,square_one_right,clamp_low (show 2*(t:ℝ)-1≤0 by linarith)]
    rfl
  · intro t late
    rw [show point .right t=(1,t) from rfl,square_one_right,clamp_high (show 1≤2*(t:ℝ) by linarith)]
    rfl

theorem folded_bottom_top (f : Cell R X) (h : Foldable f b) :
    edgeClass (folded f) (folded_ok f h) .bottom=1 ∧ edgeClass (folded f) (folded_ok f h) .top=1 := by
  have endpoint (s : Side) (eq : ∀ u : Ivl, ∃ v : Ivl, EndOf v ∧ square 1 (point s u)=(v,v)) :
      edgeClass (folded f) (folded_ok f h) s=1 := by
    rw [HomotopyGroup.one_def]
    apply congrArg (fun q : GenLoop (Option R) X b => (⟦q⟧ : HomotopyGroup (Option R) X b))
    apply GenLoop.ext
    intro u
    obtain ⟨v,ends,corner⟩ := eq (u none)
    change f (square 1 (point s (u none)),_)=b
    rw [corner]
    exact h.1 _ ends ends _
  exact ⟨endpoint .bottom (fun u => ⟨0,Or.inl rfl,square_one_bottom u⟩),
    endpoint .top (fun u => ⟨1,Or.inr rfl,square_one_top u⟩)⟩

def BodyBoundary (p : Body R) : Prop := OnEdge p.1 ∨ p.2∈Cube.boundary R

def unpack (u : Option (Option R) → Ivl) : Body R :=
  ((u none,u (some none)),fun i => u (some (some i)))

theorem continuous_unpack : Continuous (unpack (R := R)) :=
  ((continuous_apply none).prodMk (continuous_apply (some none))).prodMk
    (continuous_pi fun i => continuous_apply (some (some i)))

theorem unpack_boundary {u : Option (Option R) → Ivl} (hu : u∈Cube.boundary (Option (Option R))) :
    BodyBoundary (unpack u) := by
  obtain ⟨i,hi⟩ := hu
  rcases i with _|(_|j)
  · exact Or.inl (Or.inl hi)
  · exact Or.inl (Or.inr hi)
  · exact Or.inr ⟨j,hi⟩

def packedLoop (f : Cell R X) (h : ∀ p,BodyBoundary p → f p=b) :
    GenLoop (Option (Option R)) X b :=
  ⟨f.comp ⟨unpack,continuous_unpack⟩,fun u hu => h _ (unpack_boundary hu)⟩

theorem folded_boundary (f : Cell R X) (h : ∀ p, BodyBoundary p → f p=b) :
    ∀ p, BodyBoundary p → folded f p=b := by
  intro p hp
  rcases hp with he|hr
  · exact h _ (Or.inl (square_edge _ he))
  · exact h _ (Or.inr hr)

/-- On every passive face the original and folded generalized loops
represent the same class. The homotopy fixes its entire boundary. -/
theorem passive_class (f : Cell R X) (h : ∀ p,BodyBoundary p → f p=b) :
    (⟦packedLoop (folded f) (folded_boundary f h)⟧ : HomotopyGroup (Option (Option R)) X b)=
      ⟦packedLoop f h⟧ := by
  symm
  apply Quotient.sound
  let move (z : Ivl × (Option (Option R) → Ivl)) : Body R :=
    (square z.1 (unpack z.2).1,(unpack z.2).2)
  have hu : Continuous (fun z : Ivl × (Option (Option R) → Ivl) => unpack z.2) :=
    continuous_unpack.comp' continuous_snd
  have cm : Continuous move := (continuous_square.comp' (continuous_fst.prodMk hu.fst)).prodMk hu.snd
  refine ⟨{
    toContinuousMap := f.comp ⟨move,cm⟩
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩
  · intro u
    change f (square 0 (unpack u).1,(unpack u).2)=f (unpack u)
    rw [square_zero,Prod.mk.eta]
  · intro t u hu
    have before := unpack_boundary hu
    have after : BodyBoundary (move (t,u)) := by
      rcases before with he|hr
      · exact Or.inl (square_edge _ he)
      · exact Or.inr hr
    exact (h _ after).trans (h _ (unpack_boundary hu)).symm

/-- For instance, fixing any passive coordinate gives this literal
restriction of the same full cubical map, before and after folding. -/
def passiveSlice (f : Cell (Option R) X) (v : Ivl) : Cell R X :=
  f.comp ⟨fun p : Body R => (p.1,fun i : Option R => i.elim v p.2),by
    apply Continuous.prodMk continuous_fst
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_const
    | some j => exact (continuous_apply j).comp' continuous_snd⟩

theorem passiveSlice_folded (f : Cell (Option R) X) (v : Ivl) :
    passiveSlice (folded f) v=folded (passiveSlice f v) := rfl

/-- Once all passive faces are constant, the two surviving faces are
homotopic by moving the first coordinate through the very same cube. -/
theorem surviving_faces_equal (f : Cell R X) (h : Foldable f b)
    (passive : ∀ p : Sq, ∀ w∈Cube.boundary R, f (p,w)=b) :
    edgeClass (folded f) (folded_ok f h) .left=edgeClass (folded f) (folded_ok f h) .right := by
  apply Quotient.sound
  let move (z : Ivl × (Option R → Ivl)) : Body R := ((z.1,z.2 none),fun i => z.2 (some i))
  have cm : Continuous move := by
    dsimp only [move]
    exact (continuous_fst.prodMk ((continuous_apply none).comp' continuous_snd)).prodMk
      (continuous_pi fun i => (continuous_apply (some i)).comp' continuous_snd)
  refine ⟨{
    toContinuousMap := (folded f).comp ⟨move,cm⟩
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩
  intro t u rim
  have endValue := (edgeLoop (folded f) (folded_ok f h) .left).property u rim
  refine Eq.trans ?_ endValue.symm
  obtain ⟨i,hi⟩ := rim
  cases i with
  | none =>
    rcases hi with zero|one
    · change f (square 1 (t,u none),_)=b
      rw [zero,square_one_bottom]
      exact h.1 _ (Or.inl rfl) (Or.inl rfl) _
    · change f (square 1 (t,u none),_)=b
      rw [one,square_one_top]
      exact h.1 _ (Or.inr rfl) (Or.inr rfl) _
  | some i =>
    change f (square 1 (t,u none),fun j => u (some j))=b
    exact passive _ _ ⟨i,hi⟩

/-- The oriented boundary relation for the last two axes left by the
folding induction. Multiplication uses Mathlib's composition order. -/
theorem four_face_relation (f : Cell R X) (h : Foldable f b)
    (passive : ∀ p : Sq, ∀ w∈Cube.boundary R, f (p,w)=b) :
    edgeClass f h .top * edgeClass f h .left=edgeClass f h .right * edgeClass f h .bottom := by
  rw [← folded_left_class,← folded_right_class]
  exact surviving_faces_equal f h passive

#print axioms folded_left_class
#print axioms folded_right_class
#print axioms passive_class
#print axioms four_face_relation

end SquareFold
end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks
