import CriticalEmbedding.Incidence.BaselineBlockClassification
import CriticalEmbedding.Incidence.FlaggedStarRewrite

/-!
# Coefficient uniqueness in the actual enabled and fallback baseline

Private diagonals and private-to-public entries recover each quintuple
and each triple separately. After the enabled weights have been recovered,
every other position is one of the faithful old point, edge or isolated
rows. This includes the individual fallback names of both template banks.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.FundedBaseline

open Matrix MasterGroup BaselineBlocks OldRows OldClassification
open scoped Classical BigOperators

variable {G Q T N O : Type*}

private theorem moments_determine (w : Fin 5 → ℝ)
    (h₀ : moment w 0 = 0) (h₁ : moment w 1 = 0) (h₂ : moment w 2 = 0)
    (h₃ : moment w 3 = 0) (h₄ : moment w 4 = 0) : w = 0 := by
  have h := Funded.fiveMoment_injective (w 0) (w 1) (w 2) (w 3) (w 4)
  have hs : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0 ∧ w 4 = 0 := by
    apply h <;> norm_num [moment,Fin.sum_univ_succ,Fin.val_succ] at h₀ h₁ h₂ h₃ h₄ ⊢ <;> linarith
  funext i
  fin_cases i <;> simp_all

/-- The two distinct primary *formal* readings are independent even
when their two elementary register coordinates belong to the same group. -/
theorem primary_pair_independent (p q : G × Fin 3) (hne : p ≠ q) (s t : ℝ)
    (h : ∀ g x, s*inGroup p g x + t*inGroup q g x = 0) : s = 0 ∧ t = 0 := by
  rcases p with ⟨g,a⟩
  rcases q with ⟨g',b⟩
  by_cases hgroup : g = g'
  · subst g'
    have hab : a ≠ b := fun e => hne (e ▸ rfl)
    have h₀ := h g 0
    have h₁ := h g 1
    fin_cases a <;> fin_cases b <;> norm_num [inGroup,primary] at hab h₀ h₁ ⊢ <;> constructor <;> linarith
  · obtain ⟨x,hx⟩ := primary_nonzero a
    obtain ⟨y,hy⟩ := primary_nonzero b
    have hx' := h g x
    have hy' := h g' y
    simp only [inGroup,if_pos rfl,if_neg hgroup.symm,if_neg hgroup,mul_zero,add_zero,zero_add] at hx' hy'
    exact ⟨(mul_eq_zero.mp hx').resolve_right hx,(mul_eq_zero.mp hy').resolve_right hy⟩

/-- Only the private coordinates assigned to this quintuple and their
actual public neighbours are needed for recovering its five weights. -/
theorem quint_zero_of_private (layout : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (i : Q)
    (hp : ∀ a b, privateBlock layout w t (.inl (i,a)) (.inl (i,b)) = 0)
    (hm : ∀ a c, mixed layout w t (.inl (i,a)) c = 0) : w i = 0 := by
  have h₀ : moment (w i) 0 = 0 := by simpa [privateBlock] using hp 0 0
  have h₁ : moment (w i) 1 = 0 := by simpa [privateBlock] using hp 0 1
  have h₂ : moment (w i) 2 = 0 := by simpa [privateBlock] using hp 1 1
  obtain ⟨x,hx⟩ := primary_nonzero (layout.quint i).2
  have hmom (a : Fin 2) : moment (w i) (3+a.val) = 0 := by
    have h := hm a ((layout.quint i).1,x)
    change moment (w i) (3+a.val) * inGroup (layout.quint i) (layout.quint i).1 x = 0 at h
    exact (mul_eq_zero.mp h).resolve_right (by simpa [inGroup] using hx)
  exact moments_determine _ h₀ h₁ h₂ (hmom 0) (hmom 1)

/-- The private diagonal and the two independent shifted public
directions recover all three true weights of one pair. -/
theorem triple_zero_of_private (layout : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (j : T)
    (hp : privateBlock layout w t (.inr j) (.inr j) = 0) (hm : ∀ c, mixed layout w t (.inr j) c = 0) : t j = 0 := by
  have hlin (g : G) (x : Fin 2) : (layout.leftShift j*t j 1)*inGroup (layout.left j) g x +
      (layout.rightShift j*t j 2)*inGroup (layout.right j) g x = 0 := by
    have hh := hm (g,x)
    change -(layout.leftShift j*t j 1)*inGroup (layout.left j) g x -
      (layout.rightShift j*t j 2)*inGroup (layout.right j) g x = 0 at hh
    linear_combination -hh
  obtain ⟨h₁,h₂⟩ := primary_pair_independent (layout.left j) (layout.right j) (layout.distinct j) _ _ hlin
  have hz₁ := (mul_eq_zero.mp h₁).resolve_left (layout.leftNonzero j)
  have hz₂ := (mul_eq_zero.mp h₂).resolve_left (layout.rightNonzero j)
  have hz₀ : t j 0 = 0 := by simpa [privateBlock,hz₁,hz₂] using hp
  funext i
  fin_cases i <;> assumption

/-- Private entries alone recover the weights in both copies of a
register. The assertion tolerates any public term. -/
theorem private_entries_injective [Fintype Q] [Fintype T] (layout : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h θ φ : G → ℝ)
    (hp : ∀ i : Private Q T, ∀ j, register layout w t h θ φ (.inl i) j = 0) : w = 0 ∧ t = 0 := by
  constructor
  · funext i
    exact quint_zero_of_private layout w t i (fun a b => hp (.inl (i,a)) (.inl (.inl (i,b))))
      (fun a c => hp (.inl (i,a)) (.inr c))
  · funext j
    exact triple_zero_of_private layout w t j (hp (.inr j) (.inl (.inr j))) (fun c => hp (.inr j) (.inr c))

private theorem masterEntry_zero (θ φ : G → ℝ) : masterEntry (Q := Q) (T := T) 0 θ φ = 0 := by
  ext i j
  rcases i with p | ⟨g,a⟩ <;> rcases j with p' | ⟨g',b⟩ <;> simp [masterEntry]

/-- A nonzero rank-one baseline on a single bank necessarily meets one
of its private coordinates. It cannot be built out of the public-only
fourth powers left over after the finite differences. -/
theorem rank_one_private [Fintype Q] [Fintype T] (layout : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (z : Vertices G Q T → ℝ) (c : ℝ) (hc : c ≠ 0) (hz : z ≠ 0)
    (he : register layout w t 0 0 0 = c • Funded.covectorSquare z) :
    ∃ p : Private Q T, z (.inl p) ≠ 0 := by
  by_contra! h
  have hp (p : Private Q T) (j : Vertices G Q T) : register layout w t 0 0 0 (.inl p) j = 0 := by
    rw [he]
    simp [Funded.covectorSquare,h]
  obtain ⟨hw,ht⟩ := private_entries_injective layout w t 0 0 0 hp
  have hmat : register layout w t 0 0 0 = 0 := by
    rw [← rawRegister_eq,hw,ht]
    simp [rawRegister,masterEntry_zero]
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact hz (funext h)
  have hh := congrFun (congrFun (he.symm.trans hmat) i) i
  exact mul_ne_zero hc (mul_ne_zero hi hi) hh

/-- A private vertex sees only its own private group and the actual
one or two public groups to which the corresponding scalar reads. -/
def neighbors [Fintype G] [Fintype Q] [Fintype T] (layout : Layout G Q T) (p : Private Q T) :
    Finset (Vertices G Q T) := match p with
  | .inl (q,_) => (Finset.univ.image (fun a : Fin 2 => Sum.inl (Sum.inl (q,a)))) ∪
      Finset.univ.image (fun x : Fin 2 => Sum.inr ((layout.quint q).1,x))
  | .inr i => {Sum.inl (Sum.inr i)} ∪
      ((Finset.univ.image (fun x : Fin 2 => Sum.inr ((layout.left i).1,x))) ∪
      Finset.univ.image (fun x : Fin 2 => Sum.inr ((layout.right i).1,x)))

theorem neighbors_card [Fintype G] [Fintype Q] [Fintype T] (layout : Layout G Q T) (p : Private Q T) :
    (neighbors layout p).card ≤ 5 := by
  rcases p with ⟨q,a⟩ | i
  · exact (Finset.card_union_le _ _).trans (by
      have hl := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
        (f := fun b => (Sum.inl (Sum.inl (q,b)) : Vertices G Q T))
      have hr := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
        (f := fun x => (Sum.inr ((layout.quint q).1,x) : Vertices G Q T))
      simp only [Finset.card_univ,Fintype.card_fin] at hl hr
      omega)
  · let l := Finset.univ.image (fun x : Fin 2 => (Sum.inr ((layout.left i).1,x) : Vertices G Q T))
    let r := Finset.univ.image (fun x : Fin 2 => (Sum.inr ((layout.right i).1,x) : Vertices G Q T))
    have hl : l.card ≤ 2 := (Finset.card_image_le).trans_eq (by simp)
    have hr : r.card ≤ 2 := (Finset.card_image_le).trans_eq (by simp)
    have lb := Finset.card_union_le l r
    change (({Sum.inl (Sum.inr i)} : Finset (Vertices G Q T)) ∪ (l ∪ r)).card ≤ 5
    exact (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton]; omega)

private theorem zero_outside_neighbors [Fintype G] [Fintype Q] [Fintype T] (layout : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (p : Private Q T) (j : Vertices G Q T)
    (hj : j ∉ neighbors layout p) : register layout w t 0 0 0 (.inl p) j = 0 := by
  rcases p with ⟨q,a⟩ | i <;> rcases j with (⟨q',b⟩ | i') | ⟨g,x⟩
  · have hne : q ≠ q' := by
      rintro rfl
      exact hj (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
    simp [register,privateBlock,hne]
  · rfl
  · have hne : (layout.quint q).1 ≠ g := by
      rintro rfl
      exact hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))
    simp [register,mixed,inGroup,hne]
  · rfl
  · have hne : i ≠ i' := by rintro rfl; exact hj (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    simp [register,privateBlock,hne]
  · have left : (layout.left i).1 ≠ g := by
      rintro rfl
      exact hj (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)))
    have right : (layout.right i).1 ≠ g := by
      rintro rfl
      exact hj (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)))
    simp [register,mixed,inGroup,left,right]

/-- In a rank-one funded part the common short coordinate vector is
supported on a concrete private neighborhood of at most five actual
elementary indices. This also supplies the manuscript's bound of six. -/
theorem rank_one_neighbor_support [Fintype G] [Fintype Q] [Fintype T] (layout : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (z : Vertices G Q T → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hz : z ≠ 0) (he : register layout w t 0 0 0 = c • Funded.covectorSquare z) :
    ∃ p : Private Q T, z (.inl p) ≠ 0 ∧ (neighbors layout p).card ≤ 5 ∧
      ∀ j, z j ≠ 0 → j ∈ neighbors layout p := by
  obtain ⟨p,hp⟩ := rank_one_private layout w t z c hc hz he
  refine ⟨p,hp,neighbors_card layout p,?_⟩
  intro j hj
  by_contra hn
  have h := zero_outside_neighbors layout w t p j hn
  rw [he] at h
  exact mul_ne_zero hc (mul_ne_zero hp hj) h

/-- One private group accounts for every nonzero measured coefficient of
a rank-one bank. Rows of other groups vanish already in private columns;
their weights are recovered separately by the five or three equations. -/
theorem rank_one_single_group [Fintype G] [Fintype Q] [Fintype T] (layout : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (z : Vertices G Q T → ℝ) (c : ℝ)
    (hc : c ≠ 0) (hz : z ≠ 0) (he : register layout w t 0 0 0 = c • Funded.covectorSquare z) :
    (∃ i : Q, (∀ j, j ≠ i → w j = 0) ∧ t = 0) ∨ (∃ i : T, w = 0 ∧ ∀ j, j ≠ i → t j = 0) := by
  obtain ⟨p,_,_,hs⟩ := rank_one_neighbor_support layout w t z c hc hz he
  have dead (j : Private Q T) (hn : Sum.inl j ∉ neighbors layout p) (k : Vertices G Q T) :
      register layout w t 0 0 0 (.inl j) k = 0 := by
    have hj : z (.inl j) = 0 := by by_contra h; exact hn (hs _ h)
    rw [he]
    simp [Funded.covectorSquare,hj]
  have quints (q : Q) (hn : ∀ a, Sum.inl (Sum.inl (q,a)) ∉ neighbors layout p) : w q = 0 :=
    quint_zero_of_private layout w t q (fun a b => dead _ (hn a) (.inl (.inl (q,b))))
      (fun a c => dead _ (hn a) (.inr c))
  have triples (j : T) (hn : Sum.inl (Sum.inr j) ∉ neighbors layout p) : t j = 0 :=
    triple_zero_of_private layout w t j (dead _ hn (.inl (.inr j))) (fun c => dead _ hn (.inr c))
  rcases p with ⟨q,a⟩ | i
  · exact Or.inl ⟨q,fun j hj => quints j (fun _ => by simp [neighbors,hj,hj.symm]),
      funext (fun j => triples j (by simp [neighbors]))⟩
  · exact Or.inr ⟨i,funext (fun q => quints q (fun _ => by simp [neighbors])),
      fun j hj => triples j (by simp [neighbors,hj,hj.symm])⟩

section Canonical

variable {L A I : Type*} {inc : L → A → Prop} [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)]
variable [Fintype Q] [Fintype T] {n q m : ℕ}

/-- The zero-strength old block has a genuinely separate isolate for every
possible disabled paid name, with its original assigned bank and position. -/
abbrev OldIsolates (I Q T : Type*) := I ⊕ (Fin 2 × PaidName Q T)
abbrev OldVertices (L A I Q T : Type*) := Vertex L A (OldIsolates I Q T)

def expandName : FullName (Name inc I) Q T ≃ Name inc (OldIsolates I Q T) where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr (.inl e)) => .inr (.inl e)
    | .inl (.inr (.inr i)) => .inr (.inr (.inl i))
    | .inr p => .inr (.inr (.inr p))
  invFun
    | .inl a => .inl (.inl a)
    | .inr (.inl e) => .inl (.inr (.inl e))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr p)) => .inr p
  left_inv := by rintro ((a | (e | i)) | p) <;> rfl
  right_inv := by rintro (a | (e | (i | p))) <;> rfl

private def unitReading {V : Type*} (i j : V) : ℝ := if i = j then 1 else 0

/-- Each old row is the square of an explicitly named first; the old
plane coefficients are exactly the signed shifts in the mixed readings. -/
def oldReading {J : Type*} (c : Edge inc → ℝ) : Name inc J → Vertex L A J → ℝ
  | .inl a => unitReading (.inr (.inl a))
  | .inr (.inl e) => fun j => unitReading (.inl e.val.1) j - c e * unitReading (.inr (.inl e.val.2)) j
  | .inr (.inr i) => unitReading (.inr (.inr i))

theorem square_oldReading {J : Type*} [Fintype J] (c : Edge inc → ℝ) (i : Name inc J) :
    Funded.covectorSquare (oldReading c i) = formalRow c i := by
  rcases i with a | (e | i) <;> rfl

def old (c : Edge inc → ℝ) (j : Name inc I) : OldVertices L A I Q T → ℝ :=
  oldReading c (expandName (.inl j))

def fallback (c : Edge inc → ℝ) (a : Fin 2) (j : PaidName Q T) : OldVertices L A I Q T → ℝ :=
  oldReading c (expandName (.inr (a,j)))

/-- Recover the paid coefficients of an enabled bank from the principal
register of the actual zero-strength table. All old and disabled names have
zero coordinates on this same register. -/
private theorem enabled_zero {N O : Type*} [Fintype N] [Fintype O]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : Fin q ≃ FullName N Q T) (t : Fin q → ℝ)
    (hzero : combination (fun i => Funded.covectorSquare (tableFirst layout enabled old fallback (name i))) t = 0)
    (a : Fin 2) (ha : enabled a) : ∀ p : PaidName Q T, t (name.symm (.inr (a,p))) = 0 := by
  let w (i : Q) (s : Fin 5) := t (name.symm (.inr (a,.inl (i,s))))
  let v (j : T) (r : Fin 3) := t (name.symm (.inr (a,.inr (j,r))))
  let C : Matrix (Fin (m+12)) (Fin m) ℝ := 0
  let code : Fin q → Fin m → ℝ := 0
  let angles : Fin 2 → Fin (m+12) → ℝ := 0
  let receive := fun _ : Fin q => (0 : Fin 2)
  have hreg := tableFormal_principal layout enabled old fallback name receive (fun _ => 1) 0 0 C code angles angles t a ha
  have he : tableFormal layout enabled old fallback name receive (fun _ => 1) 0 0 C code angles angles t = 0 := by
    simpa [tableFormal,C,combination] using hzero
  rw [he] at hreg
  have hmat : register (layout a) w v 0 0 0 = 0 := by
    simpa [C,angles,w,v] using hreg.symm
  obtain ⟨hw,hv⟩ := private_entries_injective (layout a) w v 0 0 0
    (fun i j => congrFun (congrFun hmat (.inl i)) j)
  rintro (⟨i,s⟩ | ⟨j,r⟩)
  · exact congrFun (congrFun hw i) s
  · exact congrFun (congrFun hv j) r

private theorem oldBlock_enabled (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (a : Fin 2) (ha : enabled a) (p : PaidName Q T) :
    oldBlock (Funded.covectorSquare (tableFirst layout enabled (old (I := I) c) (fallback c) (.inr (a,p)))) = 0 := by
  ext i j
  simp [oldBlock,Funded.covectorSquare,tableFirst,ha]

private theorem oldBlock_disabled (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (a : Fin 2) (ha : ¬ enabled a) (p : PaidName Q T) :
    oldBlock (Funded.covectorSquare (tableFirst layout enabled (old (I := I) c) (fallback c) (.inr (a,p)))) =
      formalRow c (expandName (.inr (a,p))) := by
  rw [← square_oldReading]
  ext i j
  simp [oldBlock,Funded.covectorSquare,tableFirst,ha,fallback]

private theorem oldBlock_old (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (j : Name inc I) :
    oldBlock (Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (.inl j))) =
      formalRow c (expandName (.inl j)) := square_oldReading _ _

/-- The entire table is formally faithful, uniformly over the two choices
of enabled flags. A zero formal matrix first kills every enabled paid
coefficient and then all coefficients in the exact old/fallback table. -/
theorem fullTable_faithful (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T) :
    let B := fun i => Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (name i))
    Function.Injective (combinationLinearMap B) := by
  intro B
  have kerzero (t : Fin q → ℝ) (ht : combination B t = 0) : t = 0 := by
    let w : FullName (Name inc I) Q T → ℝ := fun j => t (name.symm j)
    let ren := expandName (inc := inc) (I := I) (Q := Q) (T := T)
    let g : Name inc (OldIsolates I Q T) → ℝ := w ∘ ren.symm
    let actual := fun (j : FullName (Name inc I) Q T) =>
      Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) j)
    have weight (j : FullName (Name inc I) Q T) :
        w j • oldBlock (actual j) = w j • formalRow c (ren j) := by
      rcases j with o | ⟨a,p⟩
      · rw [show oldBlock (actual (.inl o)) = formalRow c (ren (.inl o)) from oldBlock_old layout enabled c o]
      · by_cases ha : enabled a
        · have hw : w (.inr (a,p)) = 0 := enabled_zero layout enabled (old c) (fallback c) name t ht a ha p
          rw [hw,zero_smul,zero_smul]
        · rw [show oldBlock (actual (.inr (a,p))) = formalRow c (ren (.inr (a,p))) from
            oldBlock_disabled layout enabled c a ha p]
    have full : (∑ j, w j • oldBlock (actual j)) = 0 := by
      rw [← name.sum_comp (fun j => w j • oldBlock (actual j))]
      ext i j
      have hn := congrFun (congrFun ht (.inl i)) (.inl j)
      simpa [w,oldBlock,actual,B,combination,Matrix.sum_apply,Matrix.smul_apply] using hn
    have hnull : Fintype.linearCombination ℝ (formalRow (O := OldIsolates I Q T) c) g = 0 := by
      rw [Fintype.linearCombination_apply,← ren.sum_comp (fun j => g j • formalRow c j)]
      simp only [g,Function.comp_apply,Equiv.symm_apply_apply]
      simpa only [weight] using full
    have hg : g = 0 := (linearCombination_formalRow_injective c hc) (hnull.trans (map_zero _).symm)
    funext i
    have hi := congrFun hg (ren (name i))
    simpa [g,w] using hi
  intro t u he
  apply sub_eq_zero.mp
  apply kerzero
  change combinationLinearMap B (t-u) = 0
  rw [map_sub,he,sub_self]

/-- Fully named plane/bank baseline corank bound. Its remaining tests are
all on material jets or on the prior sparse rank election. The true column
support comes directly from the actual formal matrix. -/
theorem funded_baseline_corank (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0)
    (hgraph : ∀ {i j : L} {a b : A}, i ≠ j → a ≠ b → inc i a → inc i b → inc j a → inc j b → False)
    (name : Fin q ≃ FullName (Name inc I) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T) ℝ) :
    let r := inverseShifts (O := OldIsolates I Q T) c
    let B := fun i => Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (name i))
    let actual := actualRows P B
    let S := fun t => columnSet (combination B t)
    (∀ t, combination actual t = 0 → (combination B t).rank ≤ 2) →
    (∀ t s, combination actual t = 0 → combination actual s = 0 → t ≠ 0 → s ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (S t ∪ S s)) ≤ 1) →
    (∀ w, Flag r w → (P.submatrix id Sum.inl).mulVec w ≠ 0) →
    (∀ t, combination actual t = 0 → t ≠ 0 → ∀ a, enabled a →
      LinearIndependent ℝ (fun i : S t ∩ {i | tag i = some a} => P.col i.val)) →
    BaselineCorankAtMostOne actual := by
  intro r B actual S hrank hunion hflag hbank
  have hold (a : Name inc I) : Held r (Funded.covectorSquare (old (I := I) (Q := Q) (T := T) c a)) := by
    rw [show Funded.covectorSquare (old (I := I) (Q := Q) (T := T) c a) = formalRow c (expandName (.inl a)) from square_oldReading _ _]
    exact formalRow_held c hc _
  have hfb (a : Fin 2) (p : PaidName Q T) : Held r (Funded.covectorSquare (fallback (I := I) c a p)) := by
    rw [show Funded.covectorSquare (fallback (I := I) c a p) = formalRow c (expandName (.inr (a,p))) from square_oldReading _ _]
    exact formalRow_held c hc _
  exact table_baseline_corank r (noRectangle_inverseShifts c hgraph) layout enabled (old c) (fallback c) hold
    (fun a _ p => hfb a p) name P S (fullTable_faithful layout enabled c hc name)
    (fun t _ hj i => zero_off_columnSet (combination B t) hj i) hrank hunion hflag
    (fun t ht hne a ha => supported_kernel_bot_of_independent_columns P _ (hbank t ht hne a ha))

end Canonical

section RetainedPlate

open CriticalEmbedding.Coefficients.Continuation

variable {I Q T : Type*} [Fintype I] [Fintype Q] [Fintype T] {n q m : ℕ}

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- Complete formal specialization to the chosen finite-projective-plane
inventory with its 4n retained lines. The old test is now the explicit
finite list of issued scalar flag readings. -/
theorem retained_funded_baseline_corank (hn : 0 < n)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ e, c e ≠ 0)
    (name : Fin q ≃ FullName (Name (fun i p => p ∈ oldRetainedLines n hn i) I) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I Q T)
      (Fin (m+12)) Q T) ℝ) :
    let r := inverseShifts (O := OldIsolates I Q T) c
    let B := fun i => Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (name i))
    let actual := actualRows P B
    let S := fun t => columnSet (combination B t)
    (∀ t, combination actual t = 0 → (combination B t).rank ≤ 2) →
    (∀ t s, combination actual t = 0 → combination actual s = 0 → t ≠ 0 → s ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (S t ∪ S s)) ≤ 1) →
    (∀ j, Issued r j → flagReading r j (P.submatrix id Sum.inl) ≠ 0) →
    (∀ t, combination actual t = 0 → t ≠ 0 → ∀ a, enabled a →
      LinearIndependent ℝ (fun i : S t ∩ {i | tag i = some a} => P.col i.val)) →
    BaselineCorankAtMostOne actual := by
  intro r B actual S hrank hunion hflag hbank
  apply funded_baseline_corank layout enabled c hc
    (fun hij hab hia hib hja hjb => hab (oldLines_noFourCycle hn hij hia hib hja hjb)) name P hrank hunion _ hbank
  intro w hw hz
  exact (no_flag_in_first_kernel_iff (P.submatrix id Sum.inl) r).mpr hflag w hz hw

end RetainedPlate

end CriticalEmbedding.Incidence.FundedBaseline
