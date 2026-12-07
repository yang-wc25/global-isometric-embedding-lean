import CriticalEmbedding.Incidence.SharpBaselineWitness

/-!
# Closed stars of the actual funded measurement graph

Every quintuple uses one primary, its two private coordinates and the two
public coordinates of that primary's group. Each triple joins its private
coordinate to the two elementary directions of each of two primary
groups. The master Hessian stays within a single public group. The old
and fallback coordinates use the retained incidence stars. All bounds
below refer to this single graph, before any material evaluation.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.FundedGraph

open Function Matrix Set MasterGroup FundedBaseline BaselineBlocks SharpBaseline OldRows OldClassification
  CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators

variable {G Q T L A I O : Type*} {q n m k Δ : ℕ}

section Register

variable [Fintype G] [Fintype Q] [Fintype T]

def quintAt (layout : Layout G Q T) (g : G) : Finset Q := Finset.univ.filter fun j => (layout.quint j).1 = g

def leftAt (layout : Layout G Q T) (g : G) : Finset T := Finset.univ.filter fun j => (layout.left j).1 = g

def rightAt (layout : Layout G Q T) (g : G) : Finset T := Finset.univ.filter fun j => (layout.right j).1 = g

@[simp] theorem mem_quintAt (l : Layout G Q T) (g : G) (j : Q) : j ∈ quintAt l g ↔ (l.quint j).1 = g := by
  simp [quintAt]

@[simp] theorem mem_leftAt (l : Layout G Q T) (g : G) (j : T) : j ∈ leftAt l g ↔ (l.left j).1 = g := by
  simp [leftAt]

@[simp] theorem mem_rightAt (l : Layout G Q T) (g : G) (j : T) : j ∈ rightAt l g ↔ (l.right j).1 = g := by
  simp [rightAt]

def publicPairs (g : G) : Finset (Vertices G Q T) :=
  Finset.univ.image fun j : Fin 2 => Sum.inr (g,j)

def quintNeighbors (layout : Layout G Q T) (g : G) : Finset (Vertices G Q T) :=
  ((quintAt layout g) ×ˢ (Finset.univ : Finset (Fin 2))).image fun j => Sum.inl (Sum.inl j)

def tripleNeighbors (layout : Layout G Q T) (g : G) : Finset (Vertices G Q T) :=
  ((leftAt layout g) ∪ (rightAt layout g)).image fun j => Sum.inl (Sum.inr j)

def publicStar (layout : Layout G Q T) (g : G) : Finset (Vertices G Q T) :=
  publicPairs g ∪ (quintNeighbors layout g ∪ tripleNeighbors layout g)

def bankStar (layout : Layout G Q T) : Vertices G Q T → Finset (Vertices G Q T)
  | .inl p => neighbors layout p
  | .inr (g,_) => publicStar layout g

theorem publicStar_card (layout : Layout G Q T) (g : G) :
    (publicStar layout g).card ≤ 2 + (quintAt layout g).card*2 + (leftAt layout g).card + (rightAt layout g).card := by
  have hpub : (publicPairs (Q := Q) (T := T) g).card ≤ 2 := Finset.card_image_le.trans_eq (by simp)
  have hq : (quintNeighbors layout g).card ≤ (quintAt layout g).card*2 :=
    Finset.card_image_le.trans_eq (by simp)
  have ht : (tripleNeighbors layout g).card ≤ (leftAt layout g).card + (rightAt layout g).card :=
    Finset.card_image_le.trans (Finset.card_union_le _ _)
  exact (Finset.card_union_le _ _).trans (by have hh := Finset.card_union_le (quintNeighbors layout g) (tripleNeighbors layout g); omega)

theorem public_mem (layout : Layout G Q T) (g : G) (s : Fin 2) : Sum.inr (g,s) ∈ publicStar layout g :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)

private theorem quint_mem (layout : Layout G Q T) (j : Q) (a : Fin 2) (g : G) (h : (layout.quint j).1 = g) :
    Sum.inl (Sum.inl (j,a)) ∈ publicStar layout g :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,a),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_univ _⟩,rfl⟩))

private theorem triple_mem (layout : Layout G Q T) (j : T) (g : G)
    (h : (layout.left j).1 = g ∨ (layout.right j).1 = g) :
    Sum.inl (Sum.inr j) ∈ publicStar layout g := by
  apply Finset.mem_union_right
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
  rcases h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

/-- Every register, uniformly in the signed coefficients, two angles
and the entire master output, is supported on the same elementary stars. -/
theorem register_supported (layout : Layout G Q T) (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ)
    (h u v : G → ℝ) (i j : Vertices G Q T) (hj : j ∉ bankStar layout i) :
    register layout w t h u v i j = 0 := by
  rcases i with (⟨q,a⟩ | l) | ⟨g,x⟩
  · rcases j with (⟨q',b⟩ | l') | ⟨g',y⟩
    · have hne : q ≠ q' := by
        rintro rfl
        exact hj (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
      simp [register,privateBlock,hne]
    · rfl
    · have hne : (layout.quint q).1 ≠ g' := by
        rintro rfl
        exact hj (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩))
      simp [register,mixed,inGroup,hne]
  · rcases j with (⟨q',b⟩ | l') | ⟨g',y⟩
    · rfl
    · have hne : l ≠ l' := by
        rintro rfl
        exact hj (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      simp [register,privateBlock,hne]
    · have hl : (layout.left l).1 ≠ g' := by
        rintro rfl
        exact hj (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)))
      have hr : (layout.right l).1 ≠ g' := by
        rintro rfl
        exact hj (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)))
      simp [register,mixed,inGroup,hl,hr]
  · rcases j with (⟨q',b⟩ | l') | ⟨g',y⟩
    · have hne : (layout.quint q').1 ≠ g := fun e => hj (quint_mem layout q' b g e)
      simp [register,mixed,inGroup,hne]
    · have hl : (layout.left l').1 ≠ g := fun e => hj (triple_mem layout l' g (Or.inl e))
      have hr : (layout.right l').1 ≠ g := fun e => hj (triple_mem layout l' g (Or.inr e))
      simp [register,mixed,inGroup,hl,hr]
    · have hg : g ≠ g' := by rintro rfl; exact hj (public_mem layout g y)
      simp [register,hg]

end Register

section NamedInventory

/-- Numerical identifiers of the three primaries assigned to each group. -/
abbrev Primary (k : ℕ) := Fin (k*3)

def primaryEquiv (k : ℕ) : Fin k × Fin 3 ≃ Primary k := finProdFinEquiv

abbrev PairIndex (k : ℕ) := {p : Primary k × Primary k // p.1 < p.2}
abbrev QuintIndex (k m : ℕ) := (Primary k × Fin m) × Fin 2
abbrev TripleIndex (k : ℕ) := PairIndex k × Fin 2

/-- Every color of every primary has two quintuple copies. Every pair
of distinct primaries has its two triple copies. Their shifts stay free. -/
def namedLayout (k m : ℕ) (c d : TripleIndex k → ℝ) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0) :
    Layout (Fin k) (QuintIndex k m) (TripleIndex k) where
  quint j := (primaryEquiv k).symm j.1.1
  left j := (primaryEquiv k).symm j.1.val.1
  right j := (primaryEquiv k).symm j.1.val.2
  distinct j := fun e => j.1.property.ne ((primaryEquiv k).symm.injective e)
  leftShift := c
  rightShift := d
  leftNonzero := hc
  rightNonzero := hd

private theorem filtered_le_by_embedding {X Y : Type*} [Fintype X] [Fintype Y] (s : Finset X)
    (f : s → Y) (hf : Injective f) : s.card ≤ Fintype.card Y := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem quint_fiber_bound (c d : TripleIndex k → ℝ) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0) (g : Fin k) :
    (quintAt (namedLayout k m c d hc hd) g).card ≤ 6*m := by
  let S := quintAt (namedLayout k m c d hc hd) g
  let read (j : S) : (Fin 3 × Fin m) × Fin 2 := ((((primaryEquiv k).symm j.val.1.1).2,j.val.1.2),j.val.2)
  have hf : Injective read := by
    intro j l h
    have hj : ((primaryEquiv k).symm j.val.1.1).1 = g := (mem_quintAt (namedLayout k m c d hc hd) g _).mp j.property
    have hl : ((primaryEquiv k).symm l.val.1.1).1 = g := (mem_quintAt (namedLayout k m c d hc hd) g _).mp l.property
    apply Subtype.ext
    refine Prod.ext (Prod.ext ((primaryEquiv k).symm.injective (Prod.ext (hj.trans hl.symm) ?_)) ?_) ?_
    · exact congrArg (fun p : (Fin 3 × Fin m) × Fin 2 => p.1.1) h
    · exact congrArg (fun p : (Fin 3 × Fin m) × Fin 2 => p.1.2) h
    · exact congrArg (fun p : (Fin 3 × Fin m) × Fin 2 => p.2) h
  have hh := filtered_le_by_embedding S read hf
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  change S.card ≤ _
  omega

theorem left_fiber_bound (c d : TripleIndex k → ℝ) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0) (g : Fin k) :
    (leftAt (namedLayout k m c d hc hd) g).card ≤ 6*(k*3) := by
  let S := leftAt (namedLayout k m c d hc hd) g
  let read (j : S) : (Fin 3 × Primary k) × Fin 2 :=
    ((((primaryEquiv k).symm j.val.1.val.1).2,j.val.1.val.2),j.val.2)
  have hf : Injective read := by
    intro j l h
    have hj : ((primaryEquiv k).symm j.val.1.val.1).1 = g := (mem_leftAt (namedLayout k m c d hc hd) g _).mp j.property
    have hl : ((primaryEquiv k).symm l.val.1.val.1).1 = g := (mem_leftAt (namedLayout k m c d hc hd) g _).mp l.property
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext ((primaryEquiv k).symm.injective (Prod.ext (hj.trans hl.symm) ?_)) ?_)) ?_
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.1.1) h
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.1.2) h
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.2) h
  have hh := filtered_le_by_embedding S read hf
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  change S.card ≤ _
  omega

theorem right_fiber_bound (c d : TripleIndex k → ℝ) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0) (g : Fin k) :
    (rightAt (namedLayout k m c d hc hd) g).card ≤ 6*(k*3) := by
  let S := rightAt (namedLayout k m c d hc hd) g
  let read (j : S) : (Fin 3 × Primary k) × Fin 2 :=
    ((((primaryEquiv k).symm j.val.1.val.2).2,j.val.1.val.1),j.val.2)
  have hf : Injective read := by
    intro j l h
    have hj : ((primaryEquiv k).symm j.val.1.val.2).1 = g := (mem_rightAt (namedLayout k m c d hc hd) g _).mp j.property
    have hl : ((primaryEquiv k).symm l.val.1.val.2).1 = g := (mem_rightAt (namedLayout k m c d hc hd) g _).mp l.property
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ((primaryEquiv k).symm.injective (Prod.ext (hj.trans hl.symm) ?_)))) ?_
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.1.2) h
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.1.1) h
    · exact congrArg (fun p : (Fin 3 × Primary k) × Fin 2 => p.2) h
  have hh := filtered_le_by_embedding S read hf
  simp only [Fintype.card_prod,Fintype.card_fin] at hh
  change S.card ≤ _
  omega

/-- Private stars have size at most five. Bounding each public incidence
fiber individually gives an absolute closed-star bound linear in the
number of colors and groups. -/
theorem named_bank_star_card (c d : TripleIndex k → ℝ) (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (i : Vertices (Fin k) (QuintIndex k m) (TripleIndex k)) :
    (bankStar (namedLayout k m c d hc hd) i).card ≤ max 5 (2+12*m+12*(k*3)) := by
  rcases i with i | ⟨g,s⟩
  · exact (neighbors_card _ _).trans (Nat.le_max_left _ _)
  · apply (publicStar_card _ _).trans
    apply le_trans _ (Nat.le_max_right _ _)
    have hq := quint_fiber_bound (m := m) c d hc hd g
    have hl := left_fiber_bound (m := m) c d hc hd g
    have hr := right_fiber_bound (m := m) c d hc hd g
    omega

end NamedInventory

section Full

variable [Fintype G] [Fintype Q] [Fintype T]

def fullStar (old : O → Finset O) (layout : Fin 2 → Layout G Q T) :
    FullVertex O G Q T → Finset (FullVertex O G Q T)
  | .inl o => (old o).image Sum.inl
  | .inr (a,i) => (bankStar (layout a) i).image fun j => Sum.inr (a,j)

theorem fullStar_card (old : O → Finset O) (layout : Fin 2 → Layout G Q T) {K : ℕ}
    (ho : ∀ o, (old o).card ≤ K) (hb : ∀ a i, (bankStar (layout a) i).card ≤ K)
    (s : FullVertex O G Q T) : (fullStar old layout s).card ≤ K := by
  rcases s with o | ⟨a,i⟩
  · exact Finset.card_image_le.trans (ho o)
  · exact Finset.card_image_le.trans (hb a i)

/-- The angle dependence of the real trigonometric Hessian has no effect
on the support graph, even at its zeros. -/
theorem hessian_supported (old : O → Finset O) (layout : Fin 2 → Layout G Q T)
    (u w : Fin 2 → G → ℝ) (a : Fin 2) (g : G) (i j : FullVertex O G Q T) (hj : j ∉ fullStar old layout i) :
    tableHessian u w a g i j = 0 := by
  rcases i with o | ⟨b,p | ⟨k,x⟩⟩
  · rfl
  · rcases j with o | ⟨b',p' | ⟨l,y⟩⟩ <;> rfl
  · rcases j with o | ⟨b',p' | ⟨l,y⟩⟩
    · rfl
    · rfl
    · have hn : ¬ (b = a ∧ b' = a ∧ k = g ∧ l = g) := by
        rintro ⟨rfl,rfl,rfl,rfl⟩
        exact hj (Finset.mem_image.mpr ⟨Sum.inr (_,y),public_mem _ _ y,rfl⟩)
      simp [tableHessian,hn]

end Full

section Formula

variable {inc : L → A → Prop} [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)] [Fintype Q] [Fintype T]

/-- Support of the actual funded baseline with arbitrary signed weights.
Old stars come from incidence, enabled stars from the full named register,
and a disabled bank has zero entries throughout. -/
theorem baseline_supported (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T) (t : Fin q → ℝ) :
    let B := fundedSquares layout enabled c name
    let D := combination B t
    ∀ i j, j ∉ fullStar (oldStar inc) layout i → D i j = 0 := by
  intro B D i j hj
  have h := funded_compatible layout enabled c hc name t
  have hsym : D.IsSymm := by
    ext i j
    change combination B t j i = combination B t i j
    simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    change t k * (_ * _) = t k * (_ * _)
    ring
  rcases i with o | ⟨a,x⟩ <;> rcases j with p | ⟨b,y⟩
  · apply held_zero_off_star c (oldBlock D) (hsym.submatrix Sum.inl) h.old
    intro hp
    apply hj
    simp only [fullStar,Finset.mem_image]
    exact ⟨p,hp,rfl⟩
  · exact h.diagonal _ _ (by simp [tag])
  · exact h.diagonal _ _ (by simp [tag])
  · by_cases hab : a = b
    · subst b
      let entry (H : Matrix (Vertices (Fin (m+12)) Q T) (Vertices (Fin (m+12)) Q T) ℝ) := H x y
      by_cases ha : enabled a
      · have row := congrArg entry (bank_principal layout enabled (old c) (fallback c) name t a ha)
        apply row.trans
        apply register_supported
        intro hy
        apply hj
        simp only [fullStar,Finset.mem_image]
        exact ⟨y,hy,rfl⟩
      · exact congrArg entry (h.disabled a ha)
    · exact h.diagonal _ _ (by simpa [tag] using hab)

/-- The full M1 formal matrix on the physical row names. The graph is
uniform over the two independently marked master vectors as well as over
the later actual aggregate outputs, all angles and pulse reweightings. -/
theorem M1_supported (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T)
    (t : Fin q → ℝ) (w u v : Fin 2 → Fin (m+12) → ℝ) :
    let D := combination (fundedSquares layout enabled c name) t + ∑ a, combination (tableHessian u v a) (w a)
    ∀ i j, j ∉ fullStar (oldStar inc) layout i → D i j = 0 := by
  intro D i j hj
  have h₀ := baseline_supported layout enabled c hc name t i j hj
  have h₁ (a : Fin 2) (g : Fin (m+12)) : tableHessian u v a g i j = 0 :=
    hessian_supported (oldStar inc) layout u v a g i j hj
  change (combination (fundedSquares layout enabled c name) t + _) i j = 0
  simp only [Matrix.add_apply,h₀,zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  simp [combination,Matrix.sum_apply,Matrix.smul_apply,h₁]

theorem actual_table_supported (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ)
    (V : Fin q → Fin m → ℝ) (u v : Fin 2 → Fin (m+12) → ℝ) (t : Fin q → ℝ) :
    let T := tableFormal layout enabled (old c) (fallback c) name receiver D z δ C V u v t
    ∀ i j, j ∉ fullStar (oldStar inc) layout i → T i j = 0 :=
  M1_supported layout enabled c hc name (fun i => D i*t i) (fun a => C.mulVec (actualMasterOutput receiver z V δ t a)) u v

end Formula

section Bounds

/-- A degree budget shared by old edges, fallback isolates, public
coordinates and actual private copy vertices. -/
def extendedDegree (Δ : ℕ) : ℕ := max (Δ+1) (max 5 (2+12*codeDimension Δ+12*(groupCount Δ*3)))

theorem extendedDegree_formula (Δ : ℕ) : extendedDegree Δ = 96*Δ+1634 := by
  simp only [extendedDegree,groupCount,codeDimension,siteColorBound]
  omega

theorem retained_extendedDegree (hn : 0 < n) :
    extendedDegree (2^retainedPlaneExponent n+1) ≤ 2200*(Nat.sqrt n+1) := by
  let p := 2^retainedPlaneExponent n
  have hp : p^2 < 16*n := retainedOrderSquare_lt hn
  have hs : n < (Nat.sqrt n+1)^2 := Nat.lt_succ_sqrt' n
  have hp' : p ≤ 4*(Nat.sqrt n+1) := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h.le 2
    nlinarith
  rw [extendedDegree_formula]
  change 96*(p+1)+1634 ≤ 2200*(Nat.sqrt n+1)
  omega

variable {inc : L → A → Prop} [Fintype L] [Fintype A]

theorem named_fullStar_card (hL : ∀ l, Nat.card {a : A // inc l a} ≤ Δ)
    (hA : ∀ a, Nat.card {l : L // inc l a} ≤ Δ)
    (c d : Fin 2 → TripleIndex (groupCount Δ) → ℝ) (hc : ∀ a j, c a j ≠ 0) (hd : ∀ a j, d a j ≠ 0)
    (i : FullVertex (Vertex L A I) (Fin (groupCount Δ)) (QuintIndex (groupCount Δ) (codeDimension Δ))
      (TripleIndex (groupCount Δ))) :
    let layout := fun a => namedLayout (groupCount Δ) (codeDimension Δ) (c a) (d a) (hc a) (hd a)
    (fullStar (oldStar inc) layout i).card ≤ extendedDegree Δ := by
  intro layout
  apply fullStar_card
  · intro j
    exact (oldStar_card hL hA j).trans (Nat.le_max_left _ _)
  · intro a j
    exact (named_bank_star_card (m := codeDimension Δ) (c a) (d a) (hc a) (hd a) j).trans (Nat.le_max_right _ _)

end Bounds

section RealSymmetry

variable [Fintype Q] [Fintype T] [Fintype G]

private theorem hessian_swap (a b : ℝ) (x y : Fin 2) : primaryHessian a b y x = primaryHessian a b x y := by
  by_cases he : x = y
  · subst y; rfl
  · simp [primaryHessian,he,Ne.symm he]

theorem tableHessian_symm (u v : Fin 2 → G → ℝ) (a : Fin 2) (g : G) :
    (tableHessian (O := O) (Q := Q) (T := T) u v a g).IsSymm := by
  ext i j
  rcases i with o | ⟨b,p | ⟨k,x⟩⟩ <;> rcases j with o' | ⟨b',p' | ⟨l,y⟩⟩ <;> try rfl
  by_cases h : b = a ∧ b' = a ∧ k = g ∧ l = g
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp [Matrix.transpose_apply,tableHessian] <;> apply hessian_swap
  · have h' : ¬ (b' = a ∧ b = a ∧ l = g ∧ k = g) := fun z => h ⟨z.2.1,z.1,z.2.2.2,z.2.2.1⟩
    simp [Matrix.transpose_apply,tableHessian,h,h']

private theorem square_sum_symm {V : Type*} (F : Fin q → V → ℝ) (t : Fin q → ℝ) :
    (combination (fun i => Funded.covectorSquare (F i)) t).IsSymm := by
  ext i j
  change combination (fun i => Funded.covectorSquare (F i)) t j i =
    combination (fun i => Funded.covectorSquare (F i)) t i j
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Funded.covectorSquare,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem actual_table_symm {N : Type*} [Fintype N] [Fintype O]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop) (old : N → O → ℝ)
    (fallback : Fin 2 → PaidName Q T → O → ℝ) (name : Fin q ≃ FullName N Q T)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ)
    (V : Fin q → Fin m → ℝ) (u v : Fin 2 → Fin (m+12) → ℝ) (t : Fin q → ℝ) :
    (tableFormal layout enabled old fallback name receiver D z δ C V u v t).IsSymm := by
  let F := fun i => tableFirst layout enabled old fallback (name i)
  let w := fun a => C.mulVec (actualMasterOutput receiver z V δ t a)
  let B := combination (fun i => Funded.covectorSquare (F i)) (fun i => D i*t i)
  let H (a : Fin 2) := combination (tableHessian (O := O) (Q := Q) (T := T) u v a) (w a)
  have hs : B.IsSymm := square_sum_symm F (fun i => D i*t i)
  change (B + ∑ a, H a).IsSymm
  ext i j
  change (B j i + (∑ a, H a) j i) = (B i j + (∑ a, H a) i j)
  simp only [Matrix.sum_apply,hs.apply i j]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [H,combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro g _
  rw [(tableHessian_symm (O := O) (Q := Q) (T := T) u v a g).apply i j]

end RealSymmetry

section Retained

abbrev OldLine (n : ℕ) := Fin (2*n) ⊕ Fin (2*n)
abbrev oldDegree (n : ℕ) := 2^retainedPlaneExponent n+1
abbrev count (n : ℕ) := groupCount (oldDegree n)
abbrev colors (n : ℕ) := codeDimension (oldDegree n)
abbrev Quints (n : ℕ) := QuintIndex (count n) (colors n)
abbrev Triples (n : ℕ) := TripleIndex (count n)
abbrev PhysicalVertices (n : ℕ) (I : Type*) :=
  FullVertex (OldVertices (OldLine n) (RetainedPlanePoint n) I (Quints n) (Triples n)) (Fin (count n)) (Quints n) (Triples n)

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- One finite graph in exactly the sample-coordinate indexing of the
sparse Gram election. It works for every enabled pattern, relation,
pulse, angle and detector. Its bound has the same absolute constant for
every retained plane, including the additional isolate labels I. -/
theorem retained_gram_graph [Fintype I] {v : ℕ} (hn : 0 < n) (e : Fin v ≃ PhysicalVertices n I)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a i, l a i ≠ 0) (hr : ∀ a i, r a i ≠ 0) :
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ stars : Fin v → Finset (Fin v), Δ ≤ 2200*(Nat.sqrt n+1) ∧ (∀ i, (stars i).card ≤ Δ+1) ∧
      ∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ),
        (∀ s, c s ≠ 0) →
        ∀ (name : Fin q ≃ FullName (Name (fun j p => p ∈ oldRetainedLines n hn j) I) (Quints n) (Triples n))
          (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
          (V : Fin q → Fin (colors n) → ℝ) (u w : Fin 2 → Fin (count n) → ℝ) (t : Fin q → ℝ),
          let M := tableFormal layout enabled (old c) (fallback c) name receiver D z δ C V u w t
          (M.submatrix e e).IsSymm ∧ ∀ i j, j ∉ stars i → M.submatrix e e i j = 0 := by
  intro Δ layout
  let inc := fun (j : OldLine n) (p : RetainedPlanePoint n) => p ∈ oldRetainedLines n hn j
  let S : PhysicalVertices n I → Finset (PhysicalVertices n I) := fullStar (oldStar inc) layout
  let stars := fun i => (S (e i)).map e.symm.toEmbedding
  refine ⟨stars,retained_extendedDegree hn,?_,?_⟩
  · intro i
    change ((S (e i)).map e.symm.toEmbedding).card ≤ Δ+1
    rw [Finset.card_map]
    exact (named_fullStar_card (fun j => (oldLineDegree hn j).le) (oldPointDegree_le hn) l r hl hr (e i)).trans (Nat.le_succ _)
  · intro enabled c hc name receiver D z δ C V u w t M
    refine ⟨(actual_table_symm layout enabled (old c) (fallback c) name receiver D z δ C V u w t).submatrix e,?_⟩
    intro i j hj
    apply actual_table_supported layout enabled c hc name receiver D z δ C V u w t (e i) (e j)
    intro h
    exact hj (Finset.mem_map.mpr ⟨e j,h,e.symm_apply_apply j⟩)

end Retained

end CriticalEmbedding.Incidence.FundedGraph
