import CriticalEmbedding.Incidence.ActualMasterRows
import CriticalEmbedding.Incidence.AlgebraLemmas
import CriticalEmbedding.Incidence.CodeDistance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The public-group rank obstruction for the two master codes

At zero measuring coupling a quintuple contributes five ordinary squares.
Its private principal and mixed entries read moments zero through four of
the same five coefficients. Each pair triple uses a single private donor and
two distinct primaries. This section counts live groups on the actual formal
public and private submatrix from lines 741–770 of the manuscript.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.MasterGroup

open scoped BigOperators Classical
open Matrix

/-- A triangular three by three minor certifies rank at least three. The
chosen row and column maps need not name the same coordinates. -/
private theorem rank_ge_three {I J : Type*} [Fintype I] [Fintype J] (D : Matrix I J ℝ)
    (i j k : I) (a b c : J) (ha : D i a ≠ 0) (hb : D j b ≠ 0) (hc : D k c ≠ 0)
    (hab : D i b = 0) (hac : D i c = 0) (hbc : D j c = 0) : 3 ≤ D.rank := by
  let rows : Fin 3 → I := ![i,j,k]
  let cols : Fin 3 → J := ![a,b,c]
  let S := D.submatrix rows cols
  have hdet : S.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    change D i a * D j b * D k c - D i a * D j c * D k b - D i b * D j a * D k c +
      D i b * D j c * D k a + D i c * D j a * D k b - D i c * D j b * D k a ≠ 0
    simp [hab, hac, hbc, ha, hb, hc]
  calc
    3 = S.rank := by simpa using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ D.rank := D.rank_submatrix_le rows cols

/-- Choose at most two actual rows whose group supports cover all nonzero
entries of a rank-at-most-two private-to-public array. A third uncovered
entry would complete a triangular minor. -/
theorem private_groups_cover {R G C : Type*} [Fintype R] [Fintype C]
    (D : Matrix R C ℝ) (group : C → G) (touch : R → Finset G)
    (hsupport : ∀ i c, group c ∉ touch i → D i c = 0) (hsize : ∀ i, (touch i).card ≤ 2)
    (hrank : D.rank ≤ 2) :
    ∃ S : Finset G, S.card ≤ 4 ∧ ∀ i c, group c ∉ S → D i c = 0 := by
  classical
  by_cases hfirst : ∃ i a, D i a ≠ 0
  · obtain ⟨i,a,ha⟩ := hfirst
    by_cases hsecond : ∃ j b, group b ∉ touch i ∧ D j b ≠ 0
    · obtain ⟨j,b,hbgroup,hb⟩ := hsecond
      refine ⟨touch i ∪ touch j, (Finset.card_union_le _ _).trans (by have := hsize i; have := hsize j; omega), ?_⟩
      intro k c hcgroup
      by_contra hc
      have hgi : group c ∉ touch i := fun h => hcgroup (Finset.mem_union_left _ h)
      have hgj : group c ∉ touch j := fun h => hcgroup (Finset.mem_union_right _ h)
      have hh := rank_ge_three D i j k a b c ha hb hc (hsupport i b hbgroup) (hsupport i c hgi) (hsupport j c hgj)
      omega
    · push_neg at hsecond
      exact ⟨touch i, (hsize i).trans (by decide), hsecond⟩
  · push_neg at hfirst
    exact ⟨∅, by simp, fun i c _ => hfirst i c⟩

/-- In a block-diagonal square or rectangular submatrix, at most two
distinct groups can contain a nonzero block if the ambient rank is at most two. -/
theorem block_groups_card_le_two {I J G : Type*} [Fintype I] [Fintype J]
    (D : Matrix I J ℝ) (S : Finset G) (row : G → I) (col : G → J)
    (hdiag : ∀ g ∈ S, D (row g) (col g) ≠ 0)
    (hoff : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → D (row g) (col h) = 0)
    (hrank : D.rank ≤ 2) : S.card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  have hh := rank_ge_three D (row a) (row b) (row c) (col a) (col b) (col c)
    (hdiag a ha) (hdiag b hb) (hdiag c hc) (hoff a ha b hb hab) (hoff a ha c hc hac) (hoff b hb c hc hbc)
  omega

/-- The three primary directions in each group are the two independent
coordinates and their sum. -/
def primary (a : Fin 3) (x : Fin 2) : ℝ := if a.val = 2 ∨ a.val = x.val then 1 else 0

theorem primary_nonzero (a : Fin 3) : ∃ x : Fin 2, primary a x ≠ 0 := by
  fin_cases a
  · exact ⟨0, by norm_num [primary]⟩
  · exact ⟨1, by norm_num [primary]⟩
  · exact ⟨0, by norm_num [primary]⟩

private theorem distinct_primary_coefficients {a b : Fin 3} (hab : a ≠ b) (s t : ℝ)
    (h : ∀ x, s * primary a x + t * primary b x = 0) : s = 0 ∧ t = 0 := by
  have h0 := h 0
  have h1 := h 1
  fin_cases a <;> fin_cases b <;> first
    | exact (hab rfl).elim
    | (constructor <;> norm_num [primary] at h0 h1 <;> linarith)

/-- Hessian of `cos(u) + cos(v) + cos(u+v)` in the two true elementary
coordinates. Its mixed entry comes from the sum character. -/
def primaryHessian (u v : ℝ) (i j : Fin 2) : ℝ :=
  -(Real.cos (u+v)) - (if i = j then if i = 0 then Real.cos u else Real.cos v else 0)

theorem primaryHessian_ne_zero (u v : ℝ) : ∃ i j, primaryHessian u v i j ≠ 0 := by
  by_contra! h
  have hm := h 0 1
  have hu := h 0 0
  have hv := h 1 1
  norm_num [primaryHessian] at hm hu hv
  have hcu : Real.cos u = 0 := by linarith
  have hcv : Real.cos v = 0 := by linarith
  have hs (w : ℝ) (hcos : Real.cos w = 0) : Real.sin w ≠ 0 := by
    intro hz
    have hh := Real.sin_sq_add_cos_sq w
    simp [hz,hcos] at hh
  have hh := Real.cos_add u v
  rw [hcu, hcv] at hh
  have hmul : Real.sin u * Real.sin v = 0 := by linarith
  exact mul_ne_zero (hs u hcu) (hs v hcv) hmul

/-- Real raw moment of the coefficients of the actual five squares. -/
def moment (t : Fin 5 → ℝ) (d : ℕ) : ℝ := ∑ i, t i * (i.val : ℝ) ^ d

private theorem sixth_zero_of_five {t : Fin 5 → ℝ}
    (h0 : moment t 0 = 0) (h1 : moment t 1 = 0) (h2 : moment t 2 = 0)
    (h3 : moment t 3 = 0) (h4 : moment t 4 = 0) : moment t 6 = 0 := by
  have full := Funded.fiveMoment_injective (t 0) (t 1) (t 2) (t 3) (t 4)
  have hz : t 0 = 0 ∧ t 1 = 0 ∧ t 2 = 0 ∧ t 3 = 0 ∧ t 4 = 0 := by
    apply full <;> norm_num [moment, Fin.sum_univ_succ, Fin.val_succ] at h0 h1 h2 h3 h4 ⊢ <;> linarith
  have ht : t = 0 := by funext i; fin_cases i <;> simp_all
  simp [ht, moment]

/-- Physical primary labels and nonzero shifts in the paid pairs. Public
vertices from the two copies of a type use the same `G × Fin 2`; private
quintuples and triples have their own independent names. -/
structure Layout (G Q T : Type*) where
  quint : Q → G × Fin 3
  left : T → G × Fin 3
  right : T → G × Fin 3
  distinct : ∀ t, left t ≠ right t
  leftShift : T → ℝ
  rightShift : T → ℝ
  leftNonzero : ∀ t, leftShift t ≠ 0
  rightNonzero : ∀ t, rightShift t ≠ 0

variable {G Q T : Type*}

abbrev Private (Q T : Type*) := (Q × Fin 2) ⊕ T
abbrev Public (G : Type*) := G × Fin 2
abbrev Vertices (G Q T : Type*) := Private Q T ⊕ Public G

/-- Embed a character's genuine two elementary entries in its own group. -/
def inGroup (p : G × Fin 3) (g : G) (x : Fin 2) : ℝ := if p.1 = g then primary p.2 x else 0

/-- The mixed row of one private index, with the physical moment or the
two distinct shifted primaries of that funded group. -/
def mixed (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    (p : Private Q T) (c : Public G) : ℝ :=
  match p with
  | .inl (q,x) => moment (w q) (3+x.val) * inGroup (A.quint q) c.1 c.2
  | .inr i => -(A.leftShift i * t i 1) * inGroup (A.left i) c.1 c.2 -
      (A.rightShift i * t i 2) * inGroup (A.right i) c.1 c.2

/-- The private principal matrix. A quintuple has its `B,D` coordinates;
a triple has the one private point. Distinct private groups do not interact. -/
def privateBlock (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    (p s : Private Q T) : ℝ :=
  match p,s with
  | .inl (q,x), .inl (q',y) => if q = q' then moment (w q) (x.val+y.val) else 0
  | .inr i, .inr j => if i = j then t i 0 + (A.leftShift i)^2 * t i 1 + (A.rightShift i)^2 * t i 2 else 0
  | _,_ => 0

/-- The public block contributed by a single group with the actual scalar
coefficient of its master Hessian. All other terms are the public entries
of the named funded squares. -/
def publicBlock [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (h : G → ℝ) (u v : G → ℝ) (g : G) (x y : Fin 2) : ℝ :=
  h g * primaryHessian (u g) (v g) x y +
    (∑ q, moment (w q) 6 * inGroup (A.quint q) g x * inGroup (A.quint q) g y) +
    ∑ i, (t i 1 * inGroup (A.left i) g x * inGroup (A.left i) g y +
      t i 2 * inGroup (A.right i) g x * inGroup (A.right i) g y)

/-- The same formal register in the rank test, with old vertices and the
other type omitted by principal restriction. -/
def register [Fintype Q] [Fintype T] (A : Layout G Q T) (w : Q → Fin 5 → ℝ)
    (t : T → Fin 3 → ℝ) (h : G → ℝ) (u v : G → ℝ) : Matrix (Vertices G Q T) (Vertices G Q T) ℝ :=
  fun i j => match i,j with
  | .inl p, .inl s => privateBlock A w t p s
  | .inl p, .inr c => mixed A w t p c
  | .inr c, .inl p => mixed A w t p c
  | .inr (g,x), .inr (g',y) => if g = g' then publicBlock A w t h u v g x y else 0

private def privateTouches (A : Layout G Q T) (p : Private Q T) : Finset G :=
  match p with
  | .inl (q,_) => {(A.quint q).1}
  | .inr i => {(A.left i).1, (A.right i).1}

private theorem mixedCover [Fintype G] [Fintype Q] [Fintype T] (A : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h u v : G → ℝ)
    (hr : (register A w t h u v).rank ≤ 2) :
    ∃ S : Finset G, S.card ≤ 4 ∧ ∀ p g x, g ∉ S → mixed A w t p (g,x) = 0 := by
  let D := register A w t h u v
  have hm : (D.submatrix Sum.inl Sum.inr).rank ≤ 2 := (D.rank_submatrix_le _ _).trans hr
  obtain ⟨S,hS,hcov⟩ := private_groups_cover (D.submatrix Sum.inl Sum.inr) Prod.fst (privateTouches A)
    (by
      intro p c hn
      rcases p with ⟨q,x⟩ | i
      · have hq : (A.quint q).1 ≠ c.1 := fun e => hn (by simp [privateTouches, e])
        simp [D, register, mixed, inGroup, hq]
      · have hl : (A.left i).1 ≠ c.1 := fun e => hn (by simp [privateTouches, e])
        have hr' : (A.right i).1 ≠ c.1 := fun e => hn (by simp [privateTouches, e])
        simp [D, register, mixed, inGroup, hl, hr'])
    (by
      rintro (⟨q,x⟩ | i)
      · simp [privateTouches]
      · exact Finset.card_le_two) hm
  exact ⟨S,hS,fun p g x hg => hcov p (g,x) hg⟩

/-- Public groups receiving a nonzero private principal quintuple block.
A nonzero entry, including a purely mixed `BD` entry, suffices. -/
private def principalGroups [Fintype G] (A : Layout G Q T) (w : Q → Fin 5 → ℝ) : Finset G :=
  Finset.univ.filter fun g => ∃ q, (A.quint q).1 = g ∧ ∃ x y : Fin 2, moment (w q) (x.val+y.val) ≠ 0

private theorem mem_principalGroups [Fintype G] (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (g : G) :
    g ∈ principalGroups A w ↔ ∃ q, (A.quint q).1 = g ∧ ∃ x y : Fin 2, moment (w q) (x.val+y.val) ≠ 0 := by
  simp [principalGroups]

private theorem principalGroups_card [Fintype G] [Fintype Q] [Fintype T] (A : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h u v : G → ℝ)
    (hr : (register A w t h u v).rank ≤ 2) : (principalGroups A w).card ≤ 2 := by
  by_contra! hn
  obtain ⟨g₁,g₂,g₃,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := Finset.two_lt_card_iff.mp hn
  obtain ⟨q₁,hq₁,x₁,y₁,he₁⟩ := (mem_principalGroups A w _).mp h₁
  obtain ⟨q₂,hq₂,x₂,y₂,he₂⟩ := (mem_principalGroups A w _).mp h₂
  obtain ⟨q₃,hq₃,x₃,y₃,he₃⟩ := (mem_principalGroups A w _).mp h₃
  have hq₁₂ : q₁ ≠ q₂ := fun e => h₁₂ (hq₁.symm.trans ((congrArg (fun q => (A.quint q).1) e).trans hq₂))
  have hq₁₃ : q₁ ≠ q₃ := fun e => h₁₃ (hq₁.symm.trans ((congrArg (fun q => (A.quint q).1) e).trans hq₃))
  have hq₂₃ : q₂ ≠ q₃ := fun e => h₂₃ (hq₂.symm.trans ((congrArg (fun q => (A.quint q).1) e).trans hq₃))
  let e := fun (q : Q) (x : Fin 2) => (Sum.inl (Sum.inl (q,x)) : Vertices G Q T)
  have hh := rank_ge_three (register A w t h u v) (e q₁ x₁) (e q₂ x₂) (e q₃ x₃)
    (e q₁ y₁) (e q₂ y₂) (e q₃ y₃) (by simpa [e,register,privateBlock] using he₁)
    (by simpa [e,register,privateBlock] using he₂) (by simpa [e,register,privateBlock] using he₃)
    (by simp [e,register,privateBlock,hq₁₂]) (by simp [e,register,privateBlock,hq₁₃])
    (by simp [e,register,privateBlock,hq₂₃])
  omega

private theorem quintuple_zero_outside [Fintype G] (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    {g : G} (hg : g ∉ principalGroups A w) (hm : ∀ p x, mixed A w t p (g,x) = 0)
    (q : Q) (hq : (A.quint q).1 = g) : moment (w q) 6 = 0 := by
  have hp (x y : Fin 2) : moment (w q) (x.val+y.val) = 0 := by
    by_contra h
    exact hg ((mem_principalGroups A w _).mpr ⟨q,hq,x,y,h⟩)
  obtain ⟨z,hz⟩ := primary_nonzero (A.quint q).2
  have hmixed (x : Fin 2) : moment (w q) (3+x.val) = 0 := by
    have h := hm (.inl (q,x)) z
    simp only [mixed, inGroup, hq, if_pos rfl] at h
    exact (mul_eq_zero.mp h).resolve_right hz
  exact sixth_zero_of_five (hp 0 0) (hp 0 1) (hp 1 1) (hmixed 0) (hmixed 1)

/-- Outside the private mixed support, the coefficient of each paid primary
in that group vanishes. The same-group case uses the two true two-coordinate
primary directions. -/
private theorem triple_zero_outside (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    {g : G} (hm : ∀ p x, mixed A w t p (g,x) = 0) (i : T) :
    ((A.left i).1 = g → t i 1 = 0) ∧ ((A.right i).1 = g → t i 2 = 0) := by
  let l := A.left i
  let r := A.right i
  let s := -(A.leftShift i * t i 1)
  let z := -(A.rightShift i * t i 2)
  have h (x : Fin 2) : s * inGroup l g x + z * inGroup r g x = 0 := by
    simpa only [s,z,l,r,mixed,neg_mul, sub_eq_add_neg] using hm (.inr i) x
  have hlzero (h : s = 0) : t i 1 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (A.leftNonzero i)
  have hrzero (h : z = 0) : t i 2 = 0 :=
    (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (A.rightNonzero i)
  by_cases hl : l.1 = g
  · by_cases hr : r.1 = g
    · have hn : l.2 ≠ r.2 := fun e => A.distinct i (Prod.ext (hl.trans hr.symm) e)
      have hh := distinct_primary_coefficients hn s z (fun x => by simpa [inGroup,hl,hr] using h x)
      exact ⟨fun _ => hlzero hh.1, fun _ => hrzero hh.2⟩
    · obtain ⟨x,hx⟩ := primary_nonzero l.2
      have hh : s * primary l.2 x = 0 := by simpa [inGroup,hl,hr] using h x
      exact ⟨fun _ => hlzero ((mul_eq_zero.mp hh).resolve_right hx), fun e => (hr e).elim⟩
  · by_cases hr : r.1 = g
    · obtain ⟨x,hx⟩ := primary_nonzero r.2
      have hh : z * primary r.2 x = 0 := by simpa [inGroup,hl,hr] using h x
      exact ⟨fun e => (hl e).elim, fun _ => hrzero ((mul_eq_zero.mp hh).resolve_right hx)⟩
    · exact ⟨fun e => (hl e).elim, fun e => (hr e).elim⟩

private theorem publicBlock_outside [Fintype G] [Fintype Q] [Fintype T]
    (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h u v : G → ℝ)
    {g : G} (hg : g ∉ principalGroups A w) (hm : ∀ p x, mixed A w t p (g,x) = 0) (x y : Fin 2) :
    publicBlock A w t h u v g x y = h g * primaryHessian (u g) (v g) x y := by
  have hq (q : Q) : moment (w q) 6 * inGroup (A.quint q) g x * inGroup (A.quint q) g y = 0 := by
    by_cases hq : (A.quint q).1 = g
    · simp [quintuple_zero_outside A w t hg hm q hq]
    · simp [inGroup,hq]
  have ht (i : T) : t i 1 * inGroup (A.left i) g x * inGroup (A.left i) g y +
      t i 2 * inGroup (A.right i) g x * inGroup (A.right i) g y = 0 := by
    obtain ⟨hl,hr⟩ := triple_zero_outside A w t hm i
    by_cases h₁ : (A.left i).1 = g
    · by_cases h₂ : (A.right i).1 = g
      · simp [hl h₁,hr h₂]
      · simp [hl h₁,inGroup,h₂]
    · by_cases h₂ : (A.right i).1 = g
      · simp [hr h₂,inGroup,h₁]
      · simp [inGroup,h₁,h₂]
  simp only [publicBlock, hq, ht, Finset.sum_const_zero, add_zero]

/-- The formal private/public rank obstruction in G04. Two mixed rows cover
at most four groups, two private principal blocks account for at most two
more, and at most two nonzero Hessian groups remain on their complement. -/
theorem live_master_groups_le_eight [Fintype G] [Fintype Q] [Fintype T]
    (A : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (h u v : G → ℝ)
    (hr : (register A w t h u v).rank ≤ 2) : supportCard h ≤ 8 := by
  classical
  obtain ⟨mixedGroups,hmcard,hm⟩ := mixedCover A w t h u v hr
  let bad := mixedGroups ∪ principalGroups A w
  have hbad : bad.card ≤ 6 := (Finset.card_union_le _ _).trans (by
    have := principalGroups_card A w t h u v hr
    omega)
  let live := Finset.univ.filter fun g => h g ≠ 0
  let good := live \ bad
  have hgood : good.card ≤ 2 := by
    by_contra! hh
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hh
    have get (g : G) (hg : g ∈ good) : ∃ x y, publicBlock A w t h u v g x y ≠ 0 := by
      obtain ⟨hlive, hout⟩ := Finset.mem_sdiff.mp hg
      have hz := (Finset.mem_filter.mp hlive).2
      have hmout : g ∉ mixedGroups := fun h => hout (Finset.mem_union_left _ h)
      have hpout : g ∉ principalGroups A w := fun h => hout (Finset.mem_union_right _ h)
      obtain ⟨x,y,hxy⟩ := primaryHessian_ne_zero (u g) (v g)
      refine ⟨x,y,?_⟩
      rw [publicBlock_outside A w t h u v hpout (fun p z => hm p g z hmout)]
      exact mul_ne_zero hz hxy
    obtain ⟨xa,ya,hea⟩ := get a ha
    obtain ⟨xb,yb,heb⟩ := get b hb
    obtain ⟨xc,yc,hec⟩ := get c hc
    let e := fun (g : G) (x : Fin 2) => (Sum.inr (g,x) : Vertices G Q T)
    have hthree := rank_ge_three (register A w t h u v) (e a xa) (e b xb) (e c xc)
      (e a ya) (e b yb) (e c yc) (by simpa [e,register] using hea)
      (by simpa [e,register] using heb) (by simpa [e,register] using hec)
      (by simp [e,register,hab]) (by simp [e,register,hac]) (by simp [e,register,hbc])
    omega
  have cover : live ⊆ good ∪ bad := by
    intro g hg
    by_cases hb : g ∈ bad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg,hb⟩)
  change live.card ≤ 8
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (by omega))

/-- The actual aggregate vanishes on each rank-at-most-two register, since
its fixed full-spark code has at least thirteen live rows for nonzero input. -/
theorem output_zero_of_register_rank {m : ℕ} [Fintype Q] [Fintype T]
    (A : Layout (Fin (m+12)) Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    (C : Matrix (Fin (m+12)) (Fin m) ℝ) (hdist : CodeHasDistance C)
    (v : Fin m → ℝ) (angle₁ angle₂ : Fin (m+12) → ℝ)
    (hr : (register A w t (C.mulVec v) angle₁ angle₂).rank ≤ 2) : v = 0 := by
  by_contra hn
  have hlow := hdist v hn
  have hupp := live_master_groups_le_eight A w t (C.mulVec v) angle₁ angle₂ hr
  omega

/-- Polarization of the five actual squares. The same five scalar weights
supply every principal, mixed and public entry of their contribution to
the register. This calculation precedes material substitution. -/
theorem quintuple_square_entries (t : Fin 5 → ℝ) (B D p B' D' p' : ℝ) :
    (∑ x : Fin 5, t x * (B + (x.val:ℝ) * D + (x.val:ℝ)^3 * p) *
      (B' + (x.val:ℝ) * D' + (x.val:ℝ)^3 * p')) =
    moment t 0 * (B*B') + moment t 1 * (B*D' + D*B') + moment t 2 * (D*D') +
      moment t 3 * (B*p' + p*B') + moment t 4 * (D*p' + p*D') + moment t 6 * (p*p') := by
  norm_num [moment, Fin.sum_univ_succ, Fin.val_succ] <;> ring

/-- The three actual paid squares, including both signs and the private
diagonal. Each shifted coefficient still multiplies its own public square. -/
theorem triple_square_entries (t : Fin 3 → ℝ) (c d e p s e' p' s' : ℝ) :
    t 0 * e * e' + t 1 * (p-c*e) * (p'-c*e') + t 2 * (s-d*e) * (s'-d*e') =
    (t 0 + c^2 * t 1 + d^2 * t 2) * e * e' +
      (-(c*t 1)*p - (d*t 2)*s) * e' + e * (-(c*t 1)*p' - (d*t 2)*s') +
      t 1 * p * p' + t 2 * s * s' := by ring

private theorem output_zero_when_disabled {q m : ℕ} (receiver : Fin q → Fin 2)
    (z : Fin q → ℝ) (V : Fin q → Fin m → ℝ) (δ : ℝ) (t : Fin q → ℝ) (a : Fin 2)
    (hdisabled : ∀ i, receiver i = a → z i = 0) : actualMasterOutput receiver z V δ t a = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : receiver i = a
  · simp [hi, hdisabled i hi]
  · simp [hi]

/-- Cross the G04 full-rank interface on the actual master rows. The two
rank-test hypotheses here are ordinary geometric data: the sparse election
bounds the rank of the common formal relation; on an enabled type, its
principal submatrix is the corresponding funded register. The same diagonal,
amplitudes, elected vectors and master scale appear in the material row table
and in both outputs. -/
theorem masterRows_independent_of_funded_registers {n q m : ℕ} {I : Type*} [Fintype I]
    [Fintype Q] [Fintype T] (baseline : Fin q → Matrix (Fin n) (Fin n) ℝ)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (C : Matrix (Fin (m+12)) (Fin m) ℝ) (V : Fin q → Fin m → ℝ)
    (H : Fin 2 → Fin (m+12) → Matrix (Fin n) (Fin n) ℝ)
    (hdistance : CodeHasDistance C) (hdetect : DetectsRelations baseline receiver D z V)
    (enabled : Fin 2 → Prop) (hoff : ∀ a, ¬ enabled a → ∀ i, receiver i = a → z i = 0)
    (formal : (Fin q → ℝ) → Matrix I I ℝ)
    (hrank : ∀ t, combination (masterRows baseline receiver D z δ C V H) t = 0 → (formal t).rank ≤ 2)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T)
    (vertex : Fin 2 → Vertices (Fin (m+12)) Q T → I)
    (qw : (Fin q → ℝ) → Fin 2 → Q → Fin 5 → ℝ) (tw : (Fin q → ℝ) → Fin 2 → T → Fin 3 → ℝ)
    (angle₁ angle₂ : Fin 2 → Fin (m+12) → ℝ)
    (hregister : ∀ t a, enabled a → (formal t).submatrix (vertex a) (vertex a) =
      register (layout a) (qw t a) (tw t a)
        (C.mulVec (actualMasterOutput receiver z V δ t a)) (angle₁ a) (angle₂ a)) :
    Function.Injective (combinationLinearMap (masterRows baseline receiver D z δ C V H)) := by
  apply masterRows_independent_of_zero_outputs baseline receiver D z δ C V H hδ hdetect
  intro t ht a
  by_cases ha : enabled a
  · apply output_zero_of_register_rank (layout a) (qw t a) (tw t a) C hdistance _ (angle₁ a) (angle₂ a)
    rw [← hregister t a ha]
    exact ((formal t).rank_submatrix_le _ _).trans (hrank t ht)
  · exact output_zero_when_disabled receiver z V δ t a (hoff a ha)

end CriticalEmbedding.Incidence.MasterGroup
