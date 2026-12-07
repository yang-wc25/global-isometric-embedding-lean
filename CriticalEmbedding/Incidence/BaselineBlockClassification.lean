import CriticalEmbedding.Incidence.RetainedOldRows
import CriticalEmbedding.Incidence.FundedRegisterRows

/-!
# The baseline line on the old, enabled and disabled template blocks

At a short common first-kernel factor, the off-block entries determine
every partner as soon as the factor meets two blocks. A pure old factor
uses the old flag classification; an enabled pure-template short null is
excluded by the material firsts. The disabled blocks have zero rows.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.BaselineBlocks

open OldClassification MasterGroup Matrix Set
open scoped Classical BigOperators

variable {L A O V I B : Type*} [Fintype A]

/-- A pair of coordinates in different blocks has zero mixed entry. -/
def BlockDiagonal (label : I → B) (M : Matrix I I ℝ) : Prop :=
  ∀ i j, label i ≠ label j → M i j = 0

private theorem partner_cross (label : I → B) {u v : I → ℝ} (h : BlockDiagonal label (Funded.symProduct u v))
    (i j : I) (hd : label i ≠ label j) : u i*v j + v i*u j = 0 := by
  have he := h i j hd
  change (u i*v j + v i*u j)/2 = 0 at he
  linarith

/-- One nonzero coordinate of the common factor whose partner vanishes
forces all partner coordinates on other blocks to vanish. -/
theorem outside_zero (label : I → B) {u v : I → ℝ} (h : BlockDiagonal label (Funded.symProduct u v))
    {i : I} (hu : u i ≠ 0) (hv : v i = 0) {j : I} (hd : label i ≠ label j) : v j = 0 := by
  have e := partner_cross label h i j hd
  rw [hv,zero_mul,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hu

/-- With two occupied blocks, one scalar determines the entire partner
on all blocks, even when neither block is a singleton. -/
theorem two_blocks_determine (label : I → B) {u : I → ℝ} {i j : I}
    (hi : u i ≠ 0) (hj : u j ≠ 0) (hd : label i ≠ label j)
    (v : I → ℝ) (h : BlockDiagonal label (Funded.symProduct u v)) (hz : v i = 0) : v = 0 := by
  have hjv := outside_zero label h hi hz hd
  funext k
  by_cases hk : label i = label k
  · exact outside_zero label h hj hjv (fun h' => hd (hk.trans h'.symm))
  · exact outside_zero label h hi hz hk

/-- The partner is supported in the same block as a factor supported
entirely in one block. No positivity or nondegeneracy of that block is
needed for this assertion. -/
theorem pure_partner (label : I → B) {u v : I → ℝ} (h : BlockDiagonal label (Funded.symProduct u v))
    {i : I} (hi : u i ≠ 0) (hp : ∀ j, label i ≠ label j → u j = 0) :
    ∀ j, label i ≠ label j → v j = 0 := by
  intro j hj
  have e := partner_cross label h i j hj
  rw [hp j hj,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hi

/-- There are no nonzero partners when the common factor meets three
distinct blocks. This also identifies the possible support of actual
cross-block baseline relations. -/
theorem three_blocks_zero (label : I → B) {u v : I → ℝ} (h : BlockDiagonal label (Funded.symProduct u v))
    {i j k : I} (hi : u i ≠ 0) (hj : u j ≠ 0) (hk : u k ≠ 0)
    (hij : label i ≠ label j) (hik : label i ≠ label k) (hjk : label j ≠ label k) : v = 0 := by
  apply two_blocks_determine label hi hj hij v h
  have e : (2*u j*u k)*v i = 0 := by
    linear_combination u k * partner_cross label h i j hij +
      u j * partner_cross label h i k hik - u i * partner_cross label h j k hjk
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hj) hk)

/-- With exactly two blocks, their diagonal matrices are opposite
multiples of the squares of the two component restrictions of u. -/
theorem opposite_scales (label : I → B) {u v : I → ℝ} (h : BlockDiagonal label (Funded.symProduct u v))
    {i j : I} (hi : u i ≠ 0) (hj : u j ≠ 0) (hd : label i ≠ label j) :
    ∃ c : ℝ, (∀ k, label k = label i → v k = c*u k) ∧
      (∀ k, label k = label j → v k = -c*u k) := by
  let c := v i/u i
  have hv : v i = c*u i := by simp [c,hi]
  have right (k : I) (hkj : label k = label j) : v k = -c*u k := by
    have e := partner_cross label h i k (fun he => hd (he.trans hkj))
    rw [hv] at e
    apply (mul_left_cancel₀ hi)
    linear_combination e
  refine ⟨c,?_,right⟩
  intro k hki
  have e := partner_cross label h j k (fun he => hd (he.trans hki).symm)
  rw [right j rfl] at e
  apply (mul_left_cancel₀ hj)
  linear_combination e

abbrev TableVertex (O V : Type*) := O ⊕ (Fin 2 × V)

def tag : TableVertex O V → Option (Fin 2)
  | .inl _ => none
  | .inr (a,_) => some a

def oldBlock (D : Matrix (TableVertex O V) (TableVertex O V) ℝ) : Matrix O O ℝ :=
  D.submatrix Sum.inl Sum.inl

def bankBlock (a : Fin 2) (D : Matrix (TableVertex O V) (TableVertex O V) ℝ) : Matrix V V ℝ :=
  D.submatrix (fun j => Sum.inr (a,j)) (fun j => Sum.inr (a,j))

/-- The constitutive restrictions imposed by the actual baseline. -/
structure Compatible (r : L → A → ℝ) (enabled : Fin 2 → Prop)
    (D : Matrix (TableVertex (L ⊕ A) V) (TableVertex (L ⊕ A) V) ℝ) : Prop where
  diagonal : BlockDiagonal tag D
  old : Held r (oldBlock D)
  disabled : ∀ a, ¬ enabled a → bankBlock a D = 0

private theorem held_zero (r : L → A → ℝ) : Held r (0 : Matrix (L ⊕ A) (L ⊕ A) ℝ) := by
  constructor <;> intros <;> simp

theorem compatible_combination {q : ℕ} (r : L → A → ℝ) (enabled : Fin 2 → Prop)
    (rows : Fin q → Matrix (TableVertex (L ⊕ A) V) (TableVertex (L ⊕ A) V) ℝ)
    (h : ∀ i, Compatible r enabled (rows i)) (t : Fin q → ℝ) :
    Compatible r enabled (combination rows t) := by
  constructor
  · intro i j hij
    simp [combination,Matrix.sum_apply,Matrix.smul_apply, fun k => (h k).diagonal i j hij]
  · have he : oldBlock (combination rows t) = combination (fun k => oldBlock (rows k)) t := by
      ext i j
      simp [oldBlock,combination,Matrix.sum_apply,Matrix.smul_apply]
    rw [he]
    exact held_combination r _ (fun j => (h j).old) t
  · intro a ha
    ext i j
    have he (k : Fin q) : rows k (.inr (a,i)) (.inr (a,j)) = 0 :=
      congrFun (congrFun ((h k).disabled a ha) i) j
    simp [bankBlock,combination,Matrix.sum_apply,Matrix.smul_apply,he]

private theorem restrict_old_product (u v : TableVertex (L ⊕ A) V → ℝ) :
    oldBlock (Funded.symProduct u v) = Funded.symProduct (u ∘ Sum.inl) (v ∘ Sum.inl) := rfl

private theorem restrict_bank_product (u v : TableVertex O V → ℝ) (a : Fin 2) :
    bankBlock a (Funded.symProduct u v) = Funded.symProduct (fun i => u (.inr (a,i))) (fun i => v (.inr (a,i))) := rfl

/-- For one common kernel factor, every compatible partner has a named
pivot. The pure-old branch uses the original full old held equations. -/
theorem compatible_pivot {r : L → A → ℝ} (hrect : NoRectangle r) (enabled : Fin 2 → Prop)
    (u : TableVertex (L ⊕ A) V → ℝ) (hu : u ≠ 0)
    (hflag : (∀ a j, u (.inr (a,j)) = 0) → ¬ Flag r (u ∘ Sum.inl))
    (hbank : ∀ a, enabled a → (∀ i, tag i ≠ some a → u i = 0) → False) :
    ∃ s, ∀ v, Compatible r enabled (Funded.symProduct u v) → v s = 0 → v = 0 := by
  classical
  obtain ⟨p,hp⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  by_cases second : ∃ j, tag p ≠ tag j ∧ u j ≠ 0
  · obtain ⟨j,hd,hj⟩ := second
    exact ⟨p,fun v h => two_blocks_determine tag hp hj hd v h.diagonal⟩
  · push_neg at second
    rcases p with o | ⟨a,j⟩
    · have hother (a : Fin 2) (j : V) : u (.inr (a,j)) = 0 := second _ (by simp [tag])
      have ho : (u ∘ Sum.inl : L ⊕ A → ℝ) ≠ 0 := fun e => hp (congrFun e o)
      obtain ⟨s,hs⟩ := exists_determining_coordinate hrect ho (hflag hother)
      refine ⟨.inl s,?_⟩
      intro v hv hz
      have oldHeld := hv.old
      rw [restrict_old_product] at oldHeld
      have hvold := hs _ (partner_of_held oldHeld) hz
      funext i
      rcases i with i | ⟨a,j⟩
      · exact congrFun hvold i
      · exact pure_partner tag hv.diagonal hp second _ (by simp [tag])
    · have hpu (i) (hi : tag i ≠ some a) : u i = 0 := second _ hi.symm
      by_cases ha : enabled a
      · exact (hbank a ha hpu).elim
      · refine ⟨.inr (a,j),?_⟩
        intro v hv _
        have hb := hv.disabled a ha
        rw [restrict_bank_product] at hb
        have hun : (fun i => u (.inr (a,i))) ≠ 0 := fun e => hp (congrFun e j)
        have hvbank := ((Funded.symProduct_eq_zero_iff _ _).mp hb).resolve_left hun
        funext i
        by_cases hi : tag (.inr (a,j) : TableVertex (L ⊕ A) V) = tag i
        · rcases i with o | ⟨b,k⟩
          · simp [tag] at hi
          · have hab : a = b := Option.some.inj hi
            subst b
            exact congrFun hvbank k
        · exact pure_partner tag hv.diagonal hp second i hi

/-- A named entry of the actual factor matrix recovers the pivot of a
partner without choosing a linear family of partners. -/
def pivotMap (u : I → ℝ) (p s : I) : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun D := 2*u p*D p s-u s*D p p
  map_add' D E := by simp only [Matrix.add_apply]; ring
  map_smul' a D := by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem pivotMap_eval (u v : I → ℝ) (p s : I) :
    pivotMap u p s (Funded.symProduct u v) = u p ^ 2 * v s := by
  change 2*u p*((u p*v s+v p*u s)/2)-u s*((u p*v p+v p*u p)/2) = _
  ring

theorem compatible_finrank {T : Type*} [AddCommGroup T] [Module ℝ T] {r : L → A → ℝ} (hrect : NoRectangle r)
    (enabled : Fin 2 → Prop) (u : TableVertex (L ⊕ A) V → ℝ) (hu : u ≠ 0)
    (hflag : (∀ a j, u (.inr (a,j)) = 0) → ¬ Flag r (u ∘ Sum.inl))
    (hbank : ∀ a, enabled a → (∀ i, tag i ≠ some a → u i = 0) → False)
    (D : T →ₗ[ℝ] Matrix (TableVertex (L ⊕ A) V) (TableVertex (L ⊕ A) V) ℝ) (hfaith : Function.Injective D)
    (hrows : ∀ t, Compatible r enabled (D t)) (hf : ∀ t, ∃ v, D t = Funded.symProduct u v) :
    Module.finrank ℝ T ≤ 1 := by
  obtain ⟨s,hs⟩ := compatible_pivot hrect enabled u hu hflag hbank
  obtain ⟨p,hp⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  let map := (pivotMap u p s).comp D
  have hzero (t : T) (ht : map t = 0) : t = 0 := by
    obtain ⟨v,hv⟩ := hf t
    change pivotMap u p s (D t) = 0 at ht
    rw [hv,pivotMap_eval] at ht
    have hz := hs v (hv ▸ hrows t) ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 hp))
    apply hfaith
    rw [map_zero,hv]
    exact (Funded.symProduct_eq_zero_iff _ _).mpr (Or.inr hz)
  have hinj : Function.Injective map := fun t s he => sub_eq_zero.mp (hzero (t-s) (by rw [map_sub,he,sub_self]))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- A genuine rectangular independence conclusion on the actual listed
columns gives the enabled-bank hypothesis used below. No inverse to the
entire material elementary family is required. -/
theorem supported_kernel_bot_of_independent_columns {I : Type*} [Fintype I] {n : ℕ}
    (P : Matrix (Fin n) I ℝ) (S : Set I) (hind : LinearIndependent ℝ (fun i : S => P.col i.val)) :
    Funded.supportedFirstKernel P S = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro u hu
  have sumzero : (∑ j : S, u j.val • P.col j.val) = 0 := by
    funext a
    let f := fun j => P a j * u j
    have hh := Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S) f
    have hc : (∑ j : {j : I // j ∉ S}, f j.val) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [f,hu.2 j.val j.property]
    have hfull : (∑ j, f j) = 0 := congrFun hu.1 a
    rw [hc,add_zero,hfull] at hh
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Pi.zero_apply,f,mul_comm] using hh
  have hsub := Fintype.linearIndependent_iff.mp hind (fun j : S => u j.val) sumzero
  apply (Submodule.mem_bot ℝ).mpr
  funext j
  by_cases h : j ∈ S
  · exact hsub ⟨j,h⟩
  · exact hu.2 j h

section Material

variable [Fintype L] [Fintype V] {n q : ℕ}

theorem mulVec_pure_old (P : Matrix (Fin n) (TableVertex (L ⊕ A) V) ℝ)
    (u : TableVertex (L ⊕ A) V → ℝ) (hu : ∀ a j, u (.inr (a,j)) = 0) :
    P.mulVec u = (P.submatrix id Sum.inl).mulVec (u ∘ Sum.inl) := by
  funext j
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,hu]

/-- The full geometric reduction for the block layout. A single true
rectangular first-kernel failure on a template is all that must be excluded
on that block. The old flag test only tests the old columns of the same P. -/
theorem compatibleRows_corankAtMostOne (r : L → A → ℝ) (hrect : NoRectangle r)
    (enabled : Fin 2 → Prop) (P : Matrix (Fin n) (TableVertex (L ⊕ A) V) ℝ)
    (rows : Fin q → Matrix (TableVertex (L ⊕ A) V) (TableVertex (L ⊕ A) V) ℝ)
    (hfaith : Function.Injective (combinationLinearMap rows)) (hrows : ∀ i, Compatible r enabled (rows i))
    (hsym : ∀ t, (combination rows t).IsSymm)
    (support : (Fin q → ℝ) → Set (TableVertex (L ⊕ A) V))
    (hcols : ∀ t j, j ∉ support t → ∀ i, combination rows t i j = 0)
    (hrank : ∀ t, combination (actualRows P rows) t = 0 → (combination rows t).rank ≤ 2)
    (hunion : ∀ t s, combination (actualRows P rows) t = 0 → combination (actualRows P rows) s = 0 →
      t ≠ 0 → s ≠ 0 → Module.finrank ℝ (Funded.supportedFirstKernel P (support t ∪ support s)) ≤ 1)
    (hflags : ∀ w, Flag r w → (P.submatrix id Sum.inl).mulVec w ≠ 0)
    (hbank : ∀ t, combination (actualRows P rows) t = 0 → t ≠ 0 → ∀ a, enabled a →
      Funded.supportedFirstKernel P (support t ∩ {i | tag i = some a}) = ⊥) :
    BaselineCorankAtMostOne (actualRows P rows) := by
  classical
  let K := LinearMap.ker (combinationLinearMap (actualRows P rows))
  let D := (combinationLinearMap rows).comp K.subtype
  change Module.finrank ℝ K ≤ 1
  have hf : Function.Injective D := hfaith.comp Subtype.val_injective
  have hnull (t : K) : combination (actualRows P rows) t.val = 0 := t.property
  have hcongr (t : K) : P * D t * P.transpose = 0 := by
    change P * (∑ i, t.val i • rows i) * P.transpose = 0
    simpa only [actualRows,evaluate,combination,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul] using hnull t
  by_cases hex : ∃ a : K, D a ≠ 0
  · obtain ⟨a,ha⟩ := hex
    have ht (t : K) (hn : D t ≠ 0) : t.val ≠ 0 := by
      intro hz
      exact hn ((show t = 0 from Subtype.ext hz) ▸ D.map_zero)
    obtain ⟨u,hu,hs,hfactors⟩ := Funded.exists_shared_factor_for_null_family P D
      (fun t : K => support t.val) a ha (fun t => hsym t.val) (fun t => hrank t.val (hnull t))
      hcongr (fun t => hcols t.val) (fun t h => hunion a.val t.val (hnull a) (hnull t) (ht a ha) (ht t h))
    apply compatible_finrank hrect enabled u hu _ _ D hf (fun t => compatible_combination r enabled rows hrows t.val) hfactors
    · intro hp hflag
      apply hflags _ hflag
      rw [← mulVec_pure_old P u hp]
      exact hs.1
    · intro b hb hp
      have hmem : u ∈ Funded.supportedFirstKernel P (support a.val ∩ {i | tag i = some b}) := by
        refine ⟨hs.1,?_⟩
        intro i hi
        by_cases hh : i ∈ support a.val
        · exact hp i (fun h => hi ⟨hh,h⟩)
        · exact hs.2 i hh
      rw [hbank a.val (hnull a) (ht a ha) b hb] at hmem
      exact hu ((Submodule.mem_bot ℝ).mp hmem)
  · push_neg at hex
    have hinj : Function.Injective (0 : K →ₗ[ℝ] ℝ) := fun t s _ => hf ((hex t).trans (hex s).symm)
    simpa using LinearMap.finrank_le_finrank_of_injective hinj

end Material

section Table

variable {N G Q T : Type*}

private def sourceTag (enabled : Fin 2 → Prop) : FullName N Q T → Option (Fin 2) :=
  Sum.elim (fun _ => none) (fun z => if enabled z.1 then some z.1 else none)

/-- Each baseline scalar occupies just one block. A disabled paid name
is reassigned to its actual old/fallback slot. -/
private theorem tableFirst_zero_other (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ) (name : FullName N Q T)
    (v : FullVertex O G Q T) (h : sourceTag enabled name ≠ tag v) :
    tableFirst layout enabled old fallback name v = 0 := by
  rcases name with k | ⟨a,p⟩ <;> rcases v with o | ⟨b,w⟩
  · exact (h rfl).elim
  · rfl
  · by_cases ha : enabled a
    · simp [tableFirst,ha]
    · exact (h (by simp [sourceTag,tag,ha])).elim
  · by_cases ha : enabled a
    · have hab : a ≠ b := by
        rintro rfl
        exact h (by simp [sourceTag,tag,ha])
      simp [tableFirst,hab]
    · simp [tableFirst,ha]

private theorem tableFirst_disabled (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop)
    (old : N → O → ℝ) (fallback : Fin 2 → PaidName Q T → O → ℝ)
    (name : FullName N Q T) (a : Fin 2) (ha : ¬ enabled a) (j : Vertices G Q T) :
    tableFirst layout enabled old fallback name (.inr (a,j)) = 0 := by
  rcases name with k | ⟨b,p⟩
  · rfl
  · have hbad : ¬ (enabled b ∧ b = a) := fun h => ha (h.2 ▸ h.1)
    simp [tableFirst,hbad]

theorem table_square_compatible (r : L → A → ℝ) (layout : Fin 2 → Layout G Q T)
    (enabled : Fin 2 → Prop) (old : N → L ⊕ A → ℝ) (fallback : Fin 2 → PaidName Q T → L ⊕ A → ℝ)
    (hold : ∀ i, Held r (Funded.covectorSquare (old i)))
    (hfallback : ∀ a, ¬ enabled a → ∀ p, Held r (Funded.covectorSquare (fallback a p))) (j : FullName N Q T) :
    Compatible r enabled (Funded.covectorSquare (tableFirst layout enabled old fallback j)) := by
  constructor
  · intro v w hvw
    by_cases hv : sourceTag enabled j = tag v
    · have hh : sourceTag enabled j ≠ tag w := fun e => hvw (hv.symm.trans e)
      simp [Funded.covectorSquare,tableFirst_zero_other layout enabled old fallback j w hh]
    · simp [Funded.covectorSquare,tableFirst_zero_other layout enabled old fallback j v hv]
  · rcases j with i | ⟨a,p⟩
    · exact hold i
    · by_cases h : enabled a
      · have hz : oldBlock (Funded.covectorSquare (tableFirst layout enabled old fallback (.inr (a,p)))) = 0 := by
          ext v w
          simp [oldBlock,Funded.covectorSquare,tableFirst,h]
        rw [hz]
        exact held_zero r
      · have he : oldBlock (Funded.covectorSquare (tableFirst layout enabled old fallback (.inr (a,p)))) =
            Funded.covectorSquare (fallback a p) := by
          ext v w
          simp [oldBlock,Funded.covectorSquare,tableFirst,h]
        rw [he]
        exact hfallback a h p
  · intro a ha
    ext v w
    simp [bankBlock,Funded.covectorSquare,tableFirst_disabled layout enabled old fallback j a ha]

variable [Fintype L] [Fintype G] [Fintype Q] [Fintype T] {n q : ℕ}

/-- The baseline theorem for the actual funded coordinates at zero coupling.
All off-block, symmetry, dead-bank and old-principal equations of the
named square table are proved here from its constructors. -/
theorem table_baseline_corank (r : L → A → ℝ) (hrect : NoRectangle r) (layout : Fin 2 → Layout G Q T)
    (enabled : Fin 2 → Prop) (old : N → L ⊕ A → ℝ) (fallback : Fin 2 → PaidName Q T → L ⊕ A → ℝ)
    (hold : ∀ i, Held r (Funded.covectorSquare (old i)))
    (hfallback : ∀ a, ¬ enabled a → ∀ p, Held r (Funded.covectorSquare (fallback a p)))
    (name : Fin q ≃ FullName N Q T) (P : Matrix (Fin n) (FullVertex (L ⊕ A) G Q T) ℝ)
    (support : (Fin q → ℝ) → Set (FullVertex (L ⊕ A) G Q T)) :
    let B := fun i => Funded.covectorSquare (tableFirst layout enabled old fallback (name i))
    Function.Injective (combinationLinearMap B) →
    (∀ t j, j ∉ support t → ∀ i, combination B t i j = 0) →
    (∀ t, combination (actualRows P B) t = 0 → (combination B t).rank ≤ 2) →
    (∀ t s, combination (actualRows P B) t = 0 → combination (actualRows P B) s = 0 →
      t ≠ 0 → s ≠ 0 → Module.finrank ℝ (Funded.supportedFirstKernel P (support t ∪ support s)) ≤ 1) →
    (∀ w, Flag r w → (P.submatrix id Sum.inl).mulVec w ≠ 0) →
    (∀ t, combination (actualRows P B) t = 0 → t ≠ 0 → ∀ a, enabled a →
      Funded.supportedFirstKernel P (support t ∩ {i | tag i = some a}) = ⊥) →
    BaselineCorankAtMostOne (actualRows P B) := by
  intro B hfaith hcols hrank hunion hflags hbank
  apply compatibleRows_corankAtMostOne r hrect enabled P B hfaith
    (fun i => table_square_compatible r layout enabled old fallback hold hfallback (name i)) _ support hcols hrank hunion hflags hbank
  intro t
  ext i j
  change combination B t j i = combination B t i j
  simp only [combination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro z _
  change t z * (_ * _) = t z * (_ * _)
  ring

end Table

end CriticalEmbedding.Incidence.BaselineBlocks
