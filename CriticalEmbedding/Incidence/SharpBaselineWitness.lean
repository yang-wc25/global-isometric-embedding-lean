import CriticalEmbedding.Incidence.JointBaselineDetector
import CriticalEmbedding.Coefficients.Continuation.OldPlaneInventory

/-!
# The actual short first kernel of the funded baseline

The old principal contributes at most twice its *old* closed-star size.
An occupied register meets a second block, so its principal is rank one
and the true common factor is confined to one private neighborhood. Both
registers together contribute at most ten coordinates. The resulting
ordered list is deficient in the physical first matrix used by the code.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.SharpBaseline

open Matrix Set MasterGroup BaselineBlocks OldClassification OldRows
  CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators

variable {I O V L A Q T N : Type*} {n q m v Δ : ℕ}

def live [Fintype I] (u : I → ℝ) : Finset I := Finset.univ.filter fun i => u i ≠ 0

@[simp] theorem mem_live [Fintype I] (u : I → ℝ) (i : I) : i ∈ live u ↔ u i ≠ 0 := by
  simp [live]

@[simp] theorem live_zero [Fintype I] : live (0 : I → ℝ) = ∅ := by
  ext i
  simp

private theorem live_card_sum [Fintype I] (u : I → ℝ) :
    (live u).card = ∑ i, if u i ≠ 0 then 1 else 0 := by
  simpa only [live,Nat.cast_id] using
    (Finset.natCast_card_filter (R := ℕ) (fun i => u i ≠ 0) (Finset.univ : Finset I))

/-- Exact decomposition of the support in the original vertex names. -/
theorem support_pieces [Fintype O] [Fintype V] (u : TableVertex O V → ℝ) :
    supportCard u = (live (fun i => u (.inl i))).card +
      ((live (fun j => u (.inr (0,j)))).card + (live (fun j => u (.inr (1,j)))).card) := by
  change (live u).card = _
  simp only [live_card_sum,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem partner_meets {B : Type*} (label : I → B) {u w : I → ℝ}
    (hd : BlockDiagonal label (Funded.symProduct u w)) (hw : w ≠ 0) {i : I} (hi : u i ≠ 0) :
    ∃ j, label j = label i ∧ w j ≠ 0 := by
  by_contra! h
  apply hw
  funext j
  by_cases hj : label j = label i
  · exact h j hj
  · exact outside_zero label hd hi (h i rfl) (Ne.symm hj)

private theorem old_partner {u w : TableVertex O V → ℝ}
    (hd : BlockDiagonal tag (Funded.symProduct u w)) (hw : w ≠ 0)
    (hu : (fun i : O => u (.inl i)) ≠ 0) : (fun i : O => w (.inl i)) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : O, u (.inl i) ≠ 0 := by by_contra! h; exact hu (funext h)
  obtain ⟨j,hj,hv⟩ := partner_meets tag hd hw hi
  rcases j with j | ⟨b,j⟩
  · exact fun h => hv (congrFun h j)
  · simp [tag] at hj

private theorem bank_partner {u w : TableVertex O V → ℝ}
    (hd : BlockDiagonal tag (Funded.symProduct u w)) (hw : w ≠ 0) (a : Fin 2) {i : V}
    (hi : u (.inr (a,i)) ≠ 0) : (fun j : V => w (.inr (a,j))) ≠ 0 := by
  obtain ⟨j,hj,hv⟩ := partner_meets tag hd hw hi
  rcases j with o | ⟨b,j⟩
  · simp [tag] at hj
  · have hba : b = a := Option.some.inj hj
    subst b
    exact fun h => hv (congrFun h j)

/-- Only the old graph appears in the old component bound. Zero and
nonzero old restrictions of the two factors are handled separately. -/
theorem old_support_card [Fintype O] [Fintype V] (u w : TableVertex O V → ℝ)
    (hd : BlockDiagonal tag (Funded.symProduct u w)) (hw : w ≠ 0)
    (D : Matrix (TableVertex O V) (TableVertex O V) ℝ) (hD : D = Funded.symProduct u w)
    (hsym : D.IsSymm) (hr : D.rank ≤ 2) (star : O → Finset O)
    (hstar : ∀ i, (star i).card ≤ Δ+1) (hz : ∀ i j, j ∉ star i → oldBlock D i j = 0) :
    (live (fun i : O => u (.inl i))).card ≤ 2*(Δ+1) := by
  by_cases hu : (fun i : O => u (.inl i)) = 0
  · simp [hu]
  have hv := old_partner hd hw hu
  have he : oldBlock D = Funded.symProduct (fun i : O => u (.inl i)) (fun i : O => w (.inl i)) := by rw [hD]; rfl
  have hs : live (fun i : O => u (.inl i)) ⊆ RegisteredShort.columns (oldBlock D) := by
    intro j hj
    rw [RegisteredShort.mem_columns]
    by_contra! h
    rw [he] at h
    exact (mem_live _ _).mp hj ((Funded.symProduct_zero_column_iff _ _ hu hv j).mp h).1
  have hbound := RegisteredShort.columns_card (oldBlock D) (hsym.submatrix Sum.inl) star hz hstar
  exact (Finset.card_le_card hs).trans (hbound.trans (Nat.mul_le_mul_right _ ((D.rank_submatrix_le Sum.inl Sum.inl).trans hr)))

/-- The exact register on an enabled block of the zero-strength table. -/
theorem bank_principal [Fintype N] [Fintype O] [Fintype Q] [Fintype T]
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : Fin q ≃ FullName N Q T) (t : Fin q → ℝ) (a : Fin 2) (ha : enabled a) :
    bankBlock a (combination (fun i => Funded.covectorSquare (tableFirst layout enabled old fallback (name i))) t) =
      register (layout a) (fun i s => t (name.symm (.inr (a,.inl (i,s)))))
        (fun j s => t (name.symm (.inr (a,.inr (j,s))))) 0 0 0 := by
  let C : Matrix (Fin (m+12)) (Fin m) ℝ := 0
  let code : Fin q → Fin m → ℝ := 0
  let angles : Fin 2 → Fin (m+12) → ℝ := 0
  let receive := fun _ : Fin q => (0 : Fin 2)
  have h := tableFormal_principal layout enabled old fallback name receive (fun _ => 1) 0 0 C code angles angles t a ha
  ext x y
  have entry := congrFun (congrFun h x) y
  simpa [bankBlock,Matrix.submatrix_apply,MasterGroup.bankVertex,tableFormal,combination,C,angles] using entry

/-- A register occupied by the common first-kernel vector has a second
occupied block. This step uses actual material column independence on
the register to rule out an entirely internal first null. -/
theorem occupied_bank_square [Fintype O] [Fintype V] (D : Matrix (TableVertex O V) (TableVertex O V) ℝ)
    (P : Matrix (Fin n) (TableVertex O V) ℝ) (enabled : Fin 2 → Prop)
    (u w : TableVertex O V → ℝ) (he : D = Funded.symProduct u w)
    (hd : BlockDiagonal tag D) (hdead : ∀ a, ¬ enabled a → bankBlock a D = 0)
    (hw : w ≠ 0) (hPu : u ∈ Funded.supportedFirstKernel P (columnSet D))
    (hb : ∀ a, enabled a → Funded.supportedFirstKernel P (columnSet D ∩ {j | tag j = some a}) = ⊥)
    (a : Fin 2) (hu : (fun j : V => u (.inr (a,j))) ≠ 0) :
    enabled a ∧ ∃ c : ℝ, c ≠ 0 ∧ bankBlock a D = c • Funded.covectorSquare (fun j : V => u (.inr (a,j))) := by
  obtain ⟨i,hi⟩ : ∃ j : V, u (.inr (a,j)) ≠ 0 := by by_contra! h; exact hu (funext h)
  have diag : BlockDiagonal tag (Funded.symProduct u w) := he ▸ hd
  have hw' := bank_partner diag hw a hi
  have hprod : bankBlock a D = Funded.symProduct (fun j : V => u (.inr (a,j))) (fun j : V => w (.inr (a,j))) := by
    rw [he]; rfl
  have ha : enabled a := by
    by_contra h
    exact ((Funded.symProduct_eq_zero_iff _ _).mp (hprod.symm.trans (hdead a h))).elim hu hw'
  have other : ∃ k, tag k ≠ some a ∧ u k ≠ 0 := by
    by_contra! h
    have hker : u ∈ Funded.supportedFirstKernel P (columnSet D ∩ {j | tag j = some a}) := by
      refine ⟨hPu.1,?_⟩
      intro j hj
      by_cases hz : j ∈ columnSet D
      · exact h j (fun htag => hj ⟨hz,htag⟩)
      · exact hPu.2 j hz
    rw [hb a ha] at hker
    have hzero : u = 0 := (Submodule.mem_bot ℝ).mp hker
    exact hi (congrFun hzero (Sum.inr (a,i)))
  obtain ⟨k,hk,huk⟩ := other
  obtain ⟨c,hc,_⟩ := opposite_scales tag diag hi huk (fun h => hk h.symm)
  have hcw (j : V) : w (.inr (a,j)) = c*u (.inr (a,j)) := hc _ rfl
  refine ⟨ha,c,?_,?_⟩
  · intro hz
    apply hw'
    funext j
    simp [hcw,hz]
  · rw [hprod]
    ext i j
    change (u (.inr (a,i))*w (.inr (a,j))+w (.inr (a,i))*u (.inr (a,j)))/2 =
      c*(u (.inr (a,i))*u (.inr (a,j)))
    rw [hcw i,hcw j]
    ring

/-- A nonzero bank factor also recovers the actual measured names of the
one funded group. Both conclusions come from the same bank principal. -/
theorem occupied_bank_group [Fintype Q] [Fintype T] {G : Type*} [Fintype G] (layout : Layout G Q T)
    (w : Q → Fin 5 → ℝ) (t : T → Fin 3 → ℝ) (z : Vertices G Q T → ℝ) (hz : z ≠ 0)
    (c : ℝ) (hc : c ≠ 0) (he : register layout w t 0 0 0 = c • Funded.covectorSquare z) :
    (live z).card ≤ 5 ∧
      ((∃ i : Q, (∀ j, j ≠ i → w j = 0) ∧ t = 0) ∨ (∃ j : T, w = 0 ∧ ∀ i, i ≠ j → t i = 0)) := by
  obtain ⟨p,_,hp,hmem⟩ := FundedBaseline.rank_one_neighbor_support layout w t z c hc hz he
  exact ⟨(Finset.card_le_card (show live z ⊆ FundedBaseline.neighbors layout p from
    fun j hj => hmem j ((mem_live z j).mp hj))).trans hp,
    FundedBaseline.rank_one_single_group layout w t z c hc hz he⟩

/-- Construct the ordered list of physical columns used in the short
detector incidence directly from a nonzero material first null. -/
theorem short_list_of_first_null [Fintype I] (e : Fin v ≃ I) (P : Matrix (Fin n) I ℝ)
    (u : I → ℝ) (K : ℕ) (hu : u ≠ 0) (hK : supportCard u ≤ K) (hPu : P.mulVec u = 0) :
    JointDetector.ShortWitness K (fun a j => P a (e j)) := by
  let S := live u
  let order : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let ix : Fin S.card ↪ Fin v := (order.toEmbedding.trans (Function.Embedding.subtype _)).trans e.symm.toEmbedding
  let z := fun i : Fin S.card => u (order i).val
  let M : Matrix (Fin n) (Fin S.card) ℝ := Matrix.of (selectedComplementColumns ix (fun a j => P a (e j)))
  have entry (a : Fin n) (i : Fin S.card) : M a i = P a (order i).val := by
    change P a (e (e.symm (order i).val)) = _
    rw [e.apply_symm_apply]
  have hz : z ≠ 0 := by
    obtain ⟨j,hj⟩ : ∃ j, u j ≠ 0 := by by_contra! h; exact hu (funext h)
    let j' : S := ⟨j,(mem_live _ _).mpr hj⟩
    intro h
    have hh := congrFun h (order.symm j')
    change u (order (order.symm j')).val = 0 at hh
    exact hj (by simpa [j'] using hh)
  have null : M.mulVec z = 0 := by
    funext a
    let f := fun j : I => P a j * u j
    have ht : (∑ j, f j) = 0 := congrFun hPu a
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : I => j ∈ S) f
    have hc : (∑ j : {i : I // i ∉ S}, f j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj : u j.val = 0 := by by_contra hn; exact j.property ((mem_live _ _).mpr hn)
      simp [f,hj]
    rw [hc,add_zero,ht] at hsplit
    change (∑ i, M a i * z i) = 0
    simp_rw [entry]
    let total (inst : Fintype S) : ℝ :=
      (@Finset.univ S inst).sum (fun j => f j.val)
    have same (a b : Fintype S) : total a = total b := congrArg total (Subsingleton.elim a b)
    exact (order.sum_comp (fun j : S => f j.val)).trans ((same _ _).trans hsplit)
  change S.card ≤ K at hK
  refine ⟨⟨S.card,Nat.lt_succ_of_le hK⟩,ix,?_⟩
  change M.rank < S.card
  by_contra! hr
  have hr' : M.rank = Fintype.card (Fin S.card) := le_antisymm M.rank_le_card_width (by simpa using hr)
  have hinj : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr <|
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,← Matrix.rank_eq_finrank_span_cols,hr'])
  exact hz (hinj (null.trans (by simp)))

section OldDegree

variable {inc : L → A → Prop} [Fintype L] [Fintype A]

/-- Closed stars on the original named bipartite graph with all old and
fallback isolated positions. Only incident old points or lines are added. -/
def oldStar (inc : L → A → Prop) : Vertex L A O → Finset (Vertex L A O)
  | .inl l => insert (.inl l) ((Finset.univ.filter (inc l)).image (fun p => Sum.inr (Sum.inl p)))
  | .inr (.inl p) => insert (.inr (.inl p)) ((Finset.univ.filter (fun l => inc l p)).image Sum.inl)
  | .inr (.inr o) => {Sum.inr (Sum.inr o)}

private theorem filtered_card {J : Type*} [Fintype J] (p : J → Prop) :
    (Finset.univ.filter p).card = Nat.card {j : J // p j} := by
  let e : ↥(Finset.univ.filter p) ≃ {j : J // p j} :=
    { toFun := fun j => ⟨j.val,(Finset.mem_filter.mp j.property).2⟩
      invFun := fun j => ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe,Fintype.card_congr e,Nat.card_eq_fintype_card]

theorem oldStar_card (hL : ∀ l, Nat.card {a : A // inc l a} ≤ Δ)
    (hA : ∀ a, Nat.card {l : L // inc l a} ≤ Δ) (i : Vertex L A O) :
    (oldStar inc i).card ≤ Δ+1 := by
  rcases i with l | (a | o)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((filtered_card (inc l)).le.trans (hL l))) 1)
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans ((filtered_card (fun l => inc l a)).le.trans (hA a))) 1)
  · simp [oldStar]

theorem held_zero_off_star [Fintype O] (c : Edge inc → ℝ) (D : Matrix (Vertex L A O) (Vertex L A O) ℝ)
    (hs : D.IsSymm) (hd : Held (inverseShifts c) D) :
    ∀ i j, j ∉ oldStar inc i → D i j = 0 := by
  have mixed (l : L) (p : A) (hn : ¬ inc l p) : D (.inl l) (.inr (.inl p)) = 0 :=
    hd.mixed _ _ (by simp [inverseShifts,hn])
  have iso (l : L) (o : O) : D (.inl l) (.inr (.inr o)) = 0 := hd.mixed _ _ rfl
  rintro (l | (p | o)) (k | (a | b)) hj
  · apply hd.lines
    rintro rfl
    exact hj (Finset.mem_insert_self _ _)
  · apply mixed
    intro h
    exact hj (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))
  · exact iso l b
  · rw [hs.apply (.inl k) (.inr (.inl p))]
    apply mixed
    intro h
    exact hj (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩))
  · apply hd.points
    intro e
    have hp : p = a := Sum.inl.inj e
    subst a
    exact hj (Finset.mem_insert_self _ _)
  · exact hd.points _ _ (by simp)
  · rw [hs.apply (.inl k) (.inr (.inr o))]
    exact iso k o
  · exact hd.points _ _ (by simp)
  · apply hd.points
    intro e
    have ho : o = b := Sum.inr.inj e
    subst b
    exact hj (Finset.mem_singleton_self _)

end OldDegree

section Table

open FundedBaseline

variable {inc : L → A → Prop} [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)]
  [Fintype Q] [Fintype T]

/-- The same named baseline in which the faithful synthesis, the physical
congruence and the code election take their linear combinations. -/
def fundedSquares (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I) Q T) :=
  fun i => Funded.covectorSquare (tableFirst layout enabled (old c) (fallback c) (name i))

private theorem square_combination_symm {J : Type*} (F : Fin q → J → ℝ) (t : Fin q → ℝ) :
    (combination (fun i => Funded.covectorSquare (F i)) t).IsSymm := by
  ext j k
  change combination (fun i => Funded.covectorSquare (F i)) t k j =
    combination (fun i => Funded.covectorSquare (F i)) t j k
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Funded.covectorSquare,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem funded_compatible (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T) (t : Fin q → ℝ) :
    Compatible (inverseShifts (O := OldIsolates I Q T) c) enabled (combination (fundedSquares layout enabled c name) t) := by
  let r := inverseShifts (O := OldIsolates I Q T) c
  have hold (j : Name inc I) : Held r (Funded.covectorSquare (old (I := I) (Q := Q) (T := T) c j)) := by
    rw [show Funded.covectorSquare (old (I := I) (Q := Q) (T := T) c j) = formalRow c (expandName (.inl j)) from
      square_oldReading _ _]
    exact formalRow_held c hc _
  have hfb (a : Fin 2) (p : PaidName Q T) : Held r (Funded.covectorSquare (fallback (I := I) c a p)) := by
    rw [show Funded.covectorSquare (fallback (I := I) c a p) = formalRow c (expandName (.inr (a,p))) from
      square_oldReading _ _]
    exact formalRow_held c hc _
  exact compatible_combination r enabled _ (fun i =>
    table_square_compatible r layout enabled (old c) (fallback c) hold (fun a _ p => hfb a p) (name i)) t

/-- At each actual material rank loss the named null coefficient produces
a first null supported on at most twice the old closed-star size plus ten.
The enabled register test is independence of its genuine material columns. -/
theorem funded_first_null (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T) ℝ)
    (hL : ∀ l, Nat.card {a : A // inc l a} ≤ Δ) (hA : ∀ a, Nat.card {l : L // inc l a} ≤ Δ)
    (t : Fin q → ℝ) (ht : t ≠ 0) :
    let B := fundedSquares layout enabled c name
    let D := combination B t
    combination (actualRows P B) t = 0 → D.rank ≤ 2 →
    Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D)) ≤ 1 →
    (∀ a, enabled a → LinearIndependent ℝ (fun j : {i // i ∈ columnSet D ∧ tag i = some a} => P.col j.val)) →
    ∃ u w, D = Funded.symProduct u w ∧ IsShortNull P (2*(Δ+1)+10) u := by
  intro B D hnull hr hk hbank
  have hfaith := fullTable_faithful layout enabled c hc name
  have hne : D ≠ 0 := fun h => ht (hfaith (h.trans (map_zero (combinationLinearMap B)).symm))
  have hs : D.IsSymm := square_combination_symm _ t
  have hcongr : P * D * P.transpose = 0 := by
    change P * (∑ i, t i • B i) * P.transpose = 0
    simpa only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] using hnull
  obtain ⟨u,w,he,hu,hw,hPu,_⟩ := Funded.exists_short_factor_of_null P D (columnSet D) hs hr hne hcongr
    (fun j hj i => zero_off_columnSet D hj i) hk
  have hcpt := funded_compatible layout enabled c hc name t
  have diag : BlockDiagonal tag (Funded.symProduct u w) := he ▸ hcpt.diagonal
  have h₀ := old_support_card u w diag hw D he hs hr (oldStar inc) (oldStar_card hL hA)
    (held_zero_off_star c (oldBlock D) (hs.submatrix Sum.inl) hcpt.old)
  have hb (a : Fin 2) : (live (fun j => u (.inr (a,j)))).card ≤ 5 := by
    by_cases huz : (fun j => u (.inr (a,j))) = 0
    · simp [huz]
    obtain ⟨ha,z,hz,heq⟩ := occupied_bank_square D P enabled u w he hcpt.diagonal hcpt.disabled hw hPu
      (fun a ha => supported_kernel_bot_of_independent_columns P _ (hbank a ha)) a huz
    have hreg := (bank_principal layout enabled (old c) (fallback c) name t a ha).symm.trans heq
    exact (occupied_bank_group (layout a) _ _ _ huz z hz hreg).1
  refine ⟨u,w,he,hu,?_,hPu.1⟩
  rw [support_pieces]
  have h₁ := hb 0
  have h₂ := hb 1
  omega

/-- A named deficient list for the actual finite-frame matrix. The same
old-degree parameter bounds its length, the site budget, and the detector. -/
theorem funded_short_witness (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (hc : ∀ e, c e ≠ 0) (name : Fin q ≃ FullName (Name inc I) Q T)
    (e : Fin v ≃ FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices L A I Q T) (Fin (m+12)) Q T) ℝ)
    (hL : ∀ l, Nat.card {a : A // inc l a} ≤ Δ) (hA : ∀ a, Nat.card {l : L // inc l a} ≤ Δ)
    (t : Fin q → ℝ) (ht : t ≠ 0) :
    let B := fundedSquares layout enabled c name
    let D := combination B t
    combination (actualRows P B) t = 0 → D.rank ≤ 2 →
    Module.finrank ℝ (Funded.supportedFirstKernel P (columnSet D)) ≤ 1 →
    (∀ a, enabled a → LinearIndependent ℝ (fun j : {i // i ∈ columnSet D ∧ tag i = some a} => P.col j.val)) →
    JointDetector.ShortWitness (siteColorBound Δ) (fun a j => P a (e j)) := by
  intro B D hnull hr hk hb
  obtain ⟨u,_,_,hu,hs,hPu⟩ := funded_first_null layout enabled c hc name P hL hA t ht hnull hr hk hb
  apply short_list_of_first_null e P u _ hu _ hPu
  exact hs.trans (by unfold siteColorBound; omega)

end Table

section Retained

open FundedBaseline

variable [Fintype I] [Fintype Q] [Fintype T]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

/-- At a true retained-plane defect the same tests giving baseline corank
at most one yield the short witness charged to the paid code dimension.
The degree and both closed-star bounds are evaluated on the retained lines. -/
theorem retained_baseline_exit (hn : 0 < n)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn) → ℝ) (hc : ∀ e, c e ≠ 0)
    (name : Fin q ≃ FullName (Name (fun i p => p ∈ oldRetainedLines n hn i) I) Q T)
    (e : Fin v ≃ FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I Q T) (Fin (m+12)) Q T)
    (P : Matrix (Fin n) (FullVertex (OldVertices (Fin (2*n) ⊕ Fin (2*n)) (RetainedPlanePoint n) I Q T)
      (Fin (m+12)) Q T) ℝ) :
    let Δ := 2^retainedPlaneExponent n + 1
    let r := inverseShifts (O := OldIsolates I Q T) c
    let B := fundedSquares layout enabled c name
    let actual := actualRows P B
    let S := fun t => columnSet (combination B t)
    (∀ t, combination actual t = 0 → (combination B t).rank ≤ 2) →
    (∀ t s, combination actual t = 0 → combination actual s = 0 → t ≠ 0 → s ≠ 0 →
      Module.finrank ℝ (Funded.supportedFirstKernel P (S t ∪ S s)) ≤ 1) →
    (∀ j, Issued r j → flagReading r j (P.submatrix id Sum.inl) ≠ 0) →
    (∀ t, combination actual t = 0 → t ≠ 0 → ∀ a, enabled a →
      LinearIndependent ℝ (fun i : {i // i ∈ S t ∧ tag i = some a} => P.col i.val)) →
    BaselineCorankAtMostOne actual ∧
      (∀ t, t ≠ 0 → combination actual t = 0 →
        JointDetector.ShortWitness (siteColorBound Δ) (fun a j => P a (e j))) := by
  intro Δ r B actual S hr hu hf hb
  refine ⟨retained_funded_baseline_corank hn layout enabled c hc name P hr hu hf hb,?_⟩
  intro t ht hz
  apply funded_short_witness layout enabled c hc name e P (fun l => (oldLineDegree hn l).le)
    (oldPointDegree_le hn) t ht hz (hr t hz) _ (hb t hz ht)
  change Module.finrank ℝ (Funded.supportedFirstKernel P (S t)) ≤ 1
  exact (Submodule.finrank_mono (Funded.supportedFirstKernel_mono P
    (Set.subset_union_left : S t ⊆ S t ∪ S t))).trans (hu t t hz hz ht ht)

end Retained

end CriticalEmbedding.Incidence.SharpBaseline
