import CriticalEmbedding.Incidence.FundedSupportGraph
import CriticalEmbedding.Coefficients.LargeSparseRankNormals
import CriticalEmbedding.Coefficients.MaterialRawScores

/-!
# The entire active sparse graph at a small-support M1 relation

A genuine unrelated isolate has exactly one measured name. Its full row
vanishes when that physical coefficient vanishes, including after adding
all master Hessians. The finitely many support patterns therefore keep at
most 3n ordinary isolates. Every remaining vertex is an explicitly
counted old, fallback or private/public funded vertex. This supplies the
entire-graph parameter budget in the large-rank sparse Gram calculation.
-/

noncomputable section

namespace CriticalEmbedding.Incidence.FundedInventory

open Function Set Matrix MasterGroup FundedBaseline BaselineBlocks FundedGraph SharpBaseline
  OldRows OldClassification CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators

variable {L A I Q T G : Type*} {inc : L → A → Prop} {q m n v k : ℕ}

abbrev AllVertices (L A I G Q T : Type*) := FullVertex (OldVertices L A I Q T) G Q T

def ordinaryVertex (i : I) : AllVertices L A I G Q T := .inl (.inr (.inr (.inl i)))
def ordinaryName (i : I) : FullName (Name inc I) Q T := .inl (.inr (.inr i))

def ordinarySlot (name : Fin q ≃ FullName (Name inc I) Q T) : I ↪ Fin q where
  toFun i := name.symm (ordinaryName i)
  inj' := by
    intro i j h
    exact Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (name.symm.injective h)))

/-- Genuine unrelated held positions, in the same numbering as the
material table and pulse. -/
def ordinarySlots [Fintype I] (name : Fin q ≃ FullName (Name inc I) Q T) : Finset (Fin q) :=
  Finset.univ.map (ordinarySlot name)

/-- The actual active subset is indexed by elementary isolates rather
than by the ambient number of measured positions. -/
def activeOrdinary [Fintype I] (name : Fin q ≃ FullName (Name inc I) Q T) (w : Fin q → ℝ) : Finset I :=
  Finset.univ.filter fun i => w (ordinarySlot name i) ≠ 0

theorem activeOrdinary_card [Fintype I] (name : Fin q ≃ FullName (Name inc I) Q T) (w : Fin q → ℝ) :
    (activeOrdinary name w).card = unrelatedCount (ordinarySlots name) w := by
  let e := ordinarySlot name
  have he : (activeOrdinary name w).map e = (ordinarySlots name).filter (fun i => w i ≠ 0) := by
    ext j
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩,(Finset.mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hs,hw⟩ := Finset.mem_filter.mp h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hs
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,rfl⟩
  change _ = ((ordinarySlots name).filter (fun i => w i ≠ 0)).card
  rw [← he,Finset.card_map]

section Entries

variable [Fintype L] [Fintype A] [Fintype I] [Fintype (Edge inc)] [Fintype Q] [Fintype T]

/-- All other old, enabled and fallback names read zero on this ordinary
elementary coordinate. This assertion precedes taking any square. -/
theorem ordinary_entry (layout : Fin 2 → Layout G Q T) (enabled : Fin 2 → Prop) (c : Edge inc → ℝ)
    (s : FullName (Name inc I) Q T) (i : I) :
    tableFirst layout enabled (old c) (fallback c) s (ordinaryVertex i) =
      if s = ordinaryName i then 1 else 0 := by
  rcases s with (a | (e | j)) | ⟨b,p⟩
  · simp [ordinaryName,ordinaryVertex,tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · simp [ordinaryName,ordinaryVertex,tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · simp [ordinaryName,ordinaryVertex,tableFirst,old,oldReading,expandName,namedFirst,elementaryCoordinate]
  · by_cases hb : enabled b <;>
      simp [ordinaryName,ordinaryVertex,tableFirst,hb,fallback,oldReading,expandName,namedFirst,elementaryCoordinate]

/-- The entire row, rather than just its diagonal, vanishes when its
one genuine unrelated coefficient is zero. This permits deleting the
closed star of every inactive ordinary coordinate. -/
theorem M1_ordinary_zero (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I) Q T) (w : Fin q → ℝ)
    (h u v : Fin 2 → Fin (m+12) → ℝ) (i : I) (hi : w (ordinarySlot name i) = 0)
    (j : AllVertices L A I (Fin (m+12)) Q T) :
    (combination (fundedSquares layout enabled c name) w +
      ∑ a, combination (tableHessian (O := OldVertices L A I Q T) (Q := Q) (T := T) u v a) (h a) :
      Matrix (AllVertices L A I (Fin (m+12)) Q T) (AllVertices L A I (Fin (m+12)) Q T) ℝ)
      (ordinaryVertex i) j = 0 := by
  have each (l : Fin q) : w l * fundedSquares layout enabled c name l (ordinaryVertex i) j = 0 := by
    by_cases he : name l = ordinaryName i
    · have hl : l = ordinarySlot name i := name.injective (he.trans (name.apply_symm_apply _).symm)
      simp [hl,hi]
    · change w l * (tableFirst layout enabled (old c) (fallback c) (name l) (ordinaryVertex i) * _) = 0
      rw [ordinary_entry,if_neg he,zero_mul,mul_zero]
  have hmaster (a : Fin 2) (g : Fin (m+12)) :
      tableHessian (Q := Q) (T := T) u v a g (ordinaryVertex (G := Fin (m+12)) i) j = 0 := rfl
  simp [combination,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,each,hmaster]

theorem actual_ordinary_zero (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : Edge inc → ℝ) (name : Fin q ≃ FullName (Name inc I) Q T)
    (receiver : Fin q → Fin 2) (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (m+12)) (Fin m) ℝ)
    (V : Fin q → Fin m → ℝ) (u v : Fin 2 → Fin (m+12) → ℝ) (t : Fin q → ℝ) (i : I)
    (hi : i ∉ activeOrdinary name (fun l => D l*t l)) (j : AllVertices L A I (Fin (m+12)) Q T) :
    tableFormal layout enabled (old c) (fallback c) name receiver D z δ C V u v t (ordinaryVertex i) j = 0 := by
  apply M1_ordinary_zero layout enabled c name (fun l => D l*t l)
    (fun a => C.mulVec (actualMasterOutput receiver z V δ t a)) u v i _ j
  by_contra hn
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)

end Entries

/-- Delete the ordinary isolate labels and preserve all other old,
fallback and bank vertices with their given labels and copy numbers. -/
def splitOrdinary : AllVertices L A I G Q T ≃ I ⊕ AllVertices L A Empty G Q T where
  toFun
    | .inl (.inl l) => .inr (.inl (.inl l))
    | .inl (.inr (.inl a)) => .inr (.inl (.inr (.inl a)))
    | .inl (.inr (.inr (.inl i))) => .inl i
    | .inl (.inr (.inr (.inr p))) => .inr (.inl (.inr (.inr (.inr p))))
    | .inr p => .inr (.inr p)
  invFun
    | .inl i => ordinaryVertex i
    | .inr (.inl (.inl l)) => .inl (.inl l)
    | .inr (.inl (.inr (.inl a))) => .inl (.inr (.inl a))
    | .inr (.inl (.inr (.inr (.inl e)))) => nomatch e
    | .inr (.inl (.inr (.inr (.inr p)))) => .inl (.inr (.inr (.inr p)))
    | .inr (.inr p) => .inr p
  left_inv := by rintro ((l | (a | (i | p))) | p) <;> rfl
  right_inv := by
    rintro (i | ((l | (a | (e | p))) | p)) <;> first | rfl | exact nomatch e

section Counts

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _

/-- Removing the ordinary positions leaves exactly the retained lines
and points, one fallback per possible funding name, and all coordinates
of the two banks. -/
theorem special_card :
    Fintype.card (PhysicalVertices n Empty) =
      Fintype.card (OldLine n ⊕ RetainedPlanePoint n) +
        14*Fintype.card (Quints n) + 8*Fintype.card (Triples n) + 4*count n := by
  simp only [PhysicalVertices,FullVertex,OldVertices,Vertex,OldIsolates,PaidName,Vertices,Private,Public,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_empty]
  omega

theorem quint_index_card (k m : ℕ) : Fintype.card (QuintIndex k m) = 6*k*m := by
  simp only [QuintIndex,Primary,Fintype.card_prod,Fintype.card_fin]
  ring

theorem triple_index_card_le (k : ℕ) : Fintype.card (TripleIndex k) ≤ 2*(k*3)^2 := by
  have hi : Nat.card (PairIndex k) ≤ (k*3)*(k*3) := calc
    Nat.card (PairIndex k) ≤ Nat.card (Primary k × Primary k) :=
      Nat.card_le_card_of_injective (Subtype.val : PairIndex k → _) Subtype.val_injective
    _=(k*3)*(k*3) := by simp [Primary,Nat.card_prod]
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (PairIndex k × Fin 2) ≤ _
  rw [Nat.card_prod,Nat.card_fin,pow_two,Nat.mul_comm 2]
  exact Nat.mul_le_mul_right 2 hi

/-- An absolute per-n budget for all special vertices (including every
fallback), independent of the number of genuinely unrelated raw slots. -/
theorem special_card_le (hn : 0 < n) : Fintype.card (PhysicalVertices n Empty) ≤ 7000000*n := by
  let p := 2^retainedPlaneExponent n
  have hp : 1 ≤ p := Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) _)
  have hp2 : p*p ≤ 16*n := by simpa only [p,← pow_two] using (retainedOrderSquare_lt hn).le
  have hp' : p ≤ p*p := (Nat.mul_one p).symm.le.trans (Nat.mul_le_mul_left p hp)
  have hk : count n ≤ 41*p := by
    change 2*((p+1)+3)+15+4+12 ≤ 41*p
    omega
  have hm : colors n ≤ 29*p := by
    change 2*((p+1)+3)+15+4 ≤ 29*p
    omega
  have hq : Fintype.card (Quints n) ≤ 140000*n := by
    rw [quint_index_card]
    calc
      6*count n*colors n ≤ 6*(41*p)*(29*p) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) hm
      _ = 7134*(p*p) := by ring
      _ ≤ 7134*(16*n) := Nat.mul_le_mul_left _ hp2
      _ ≤ 140000*n := by omega
  have ht : Fintype.card (Triples n) ≤ 500000*n := by
    apply (triple_index_card_le (count n)).trans
    calc
      2*(count n*3)^2 ≤ 2*(41*p*3)^2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_right 3 hk) 2)
      _ = 30258*(p*p) := by ring
      _ ≤ 30258*(16*n) := Nat.mul_le_mul_left _ hp2
      _ ≤ 500000*n := by omega
  have ho : Fintype.card (OldLine n ⊕ RetainedPlanePoint n) ≤ 36*n := by
    rw [← Nat.card_eq_fintype_card]
    exact oldVertexCount_le hn
  rw [special_card]
  omega

end Counts

section Reserve

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

abbrev FullPositions (n : ℕ) (hn : 0 < n) (I : Type*) :=
  FullName (Name (fun j p => p ∈ oldRetainedLines n hn j) I) (Quints n) (Triples n)

private theorem named_positions_card (P E I Q T : Type*) [Finite P] [Finite E] [Finite I] [Finite Q] [Finite T] :
    Nat.card (FullName (P ⊕ (E ⊕ I)) Q T)=Nat.card I+Nat.card P+Nat.card E+
      10*Nat.card Q+6*Nat.card T := by
  simp only [FullName,PaidName,Nat.card_sum,Nat.card_prod,Nat.card_fin]
  omega

theorem position_card [Fintype I] (hn : 0 < n) :
    Fintype.card (FullPositions n hn I) =
      Fintype.card I + Fintype.card (RetainedPlanePoint n) +
      Fintype.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) +
      10*Fintype.card (Quints n) + 6*Fintype.card (Triples n) := by
  simp only [← Nat.card_eq_fintype_card]
  exact named_positions_card (RetainedPlanePoint n) (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn))
    I (Quints n) (Triples n)

theorem positions_add_ordinary [Fintype I] (hn : 0 < n) :
    Fintype.card (FullPositions n hn I) = Fintype.card I + Fintype.card (FullPositions n hn Empty) := by
  rw [position_card,position_card (I := Empty),Fintype.card_empty]
  omega

theorem order_le_sqrt (hn : 0 < n) : 2^retainedPlaneExponent n ≤ 4*(Nat.sqrt n+1) := by
  have hs := Nat.lt_succ_sqrt' n
  have hp := retainedOrderSquare_lt hn
  by_contra! h
  have hh := Nat.pow_le_pow_left h.le 2
  nlinarith

/-- On the absolute tail, even the degree plus one fits the existing
846 S budget for a *closed* star. The actual full-star count is bounded
by the degree already. -/
theorem closed_star_846 (hn : 9 ≤ n) : extendedDegree (oldDegree n)+1 ≤ 846*(Nat.sqrt n+1) := by
  have hs : 3 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
  have hp := order_le_sqrt (show 0 < n by omega)
  rw [extendedDegree_formula]
  unfold oldDegree
  omega

theorem reserved_positions_le (hn : 0 < n) :
    Fintype.card (FullPositions n hn Empty) ≤ 7000020*n*(Nat.sqrt n+1) := by
  let S := Nat.sqrt n + 1
  have he : Fintype.card (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) ≤ 20*n*S := by
    rw [← Nat.card_eq_fintype_card,oldFlagCount hn]
    have hp := order_le_sqrt hn
    calc
      4*n*(2^retainedPlaneExponent n+1) ≤ 4*n*(5*S) := Nat.mul_le_mul_left _ (by dsimp [S]; omega)
      _ = 20*n*S := by ring
  have hsp := special_card_le hn
  rw [special_card,Fintype.card_sum] at hsp
  have hmono : 7000000*n ≤ 7000000*n*S := (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (by dsimp [S]; omega))
  rw [position_card,Fintype.card_empty]
  change _ ≤ 7000020*n*S
  have hsplit : 7000020*n*S = 7000000*n*S + 20*n*S := by ring
  rw [hsplit]
  omega

/-- The released ordinary count is an actual cardinality. Its dimensional
gap from N absorbs both old/funded positions and N-q=2n-1. -/
theorem released_ordinary [Fintype I] (hn : 0 < n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ FullPositions n hn I) :
    (n+1).choose 2 ≤ (ordinarySlots name).card + 7000022*n*(Nat.sqrt n+1) := by
  have ht : q = Fintype.card I + Fintype.card (FullPositions n hn Empty) := by
    simpa only [Fintype.card_fin,positions_add_ordinary (I := I) hn] using Fintype.card_congr name
  have hs := reserved_positions_le hn
  have hnq := stressHeldCount hn
  have htwice : 2*n ≤ 2*n*(Nat.sqrt n+1) := (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (by omega))
  rw [show 7000022*n*(Nat.sqrt n+1) = 7000020*n*(Nat.sqrt n+1)+2*n*(Nat.sqrt n+1) by ring]
  simp only [ordinarySlots,Finset.card_map,Finset.card_univ]
  omega

/-- After any real deletion list, pay each erased held position once.
This is the finite input used by the complex rank election. -/
theorem released_after_deletions [Fintype I] (hn : 0 < n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ FullPositions n hn I) (C : ℕ) (d : Finset (Fin q))
    (hd : d.card ≤ C*n*(Nat.sqrt n+1)) :
    (n+1).choose 2 ≤ ((ordinarySlots name) \ d).card + (7000022+C)*n*(Nat.sqrt n+1) := by
  have hh := released_ordinary hn hq name
  have hs : (ordinarySlots name).card ≤ ((ordinarySlots name) \ d).card + d.card := Finset.card_le_card_sdiff_add_card
  rw [show (7000022+C)*n*(Nat.sqrt n+1) = 7000022*n*(Nat.sqrt n+1) + C*n*(Nat.sqrt n+1) by ring]
  omega

private theorem reserve_size (n s t : ℕ) (h : 80*(1+s+2*t)≤n) : 4*t≤n-2 ∧ 2≤n := by omega

private theorem reserve_product (n c s : ℕ) (large : 2≤n) (fits : 4*(c*s)≤n-2) :
    2*(c*n*s)≤(n-1)*(n-2) := calc
  2*(c*n*s)=n*(2*(c*s)) := by ring
  _≤(2*(n-1))*(2*(c*s)) := Nat.mul_le_mul_right _ (by omega)
  _=(n-1)*(4*(c*s)) := by ring
  _≤(n-1)*(n-2) := Nat.mul_le_mul_left _ fits

private theorem reserve_choose (n cost bound : ℕ) (bill : 2*bound≤(n-1)*(n-2)) (le : cost≤bound) :
    cost≤(n-1).choose 2 := by
  rw [Nat.choose_two_right,show n-1-1=n-2 by omega]
  omega

/-- The retained names and both paid copies fit the prescribed q itself
on one absolute tail. The additional ordinary inventory and its numbering
are constructed by taking the unspent positions. -/
theorem exists_released_layout :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ hn : 0 < n, ∃ (s : ℕ) (name : Fin ((n-1).choose 2) ≃ FullPositions n hn (Fin s)),
      (n+1).choose 2 ≤ (ordinarySlots name).card + 7000022*n*(Nat.sqrt n+1) := by
  obtain ⟨n₀,h₀⟩ := inertiaSquareRootReserve 7000020
  refine ⟨n₀,?_⟩
  intro n hn₀ hn
  let S := Nat.sqrt n+1
  let q := (n-1).choose 2
  let cost := Fintype.card (FullPositions n hn Empty)
  have hf := reserved_positions_le hn
  have hsize := h₀ n hn₀ (7000020*S) le_rfl
  obtain ⟨hsmall,hnlarge⟩ := reserve_size n S (7000020*S) hsize
  have hcost : cost ≤ q := reserve_choose n cost (7000020*n*S) (reserve_product n 7000020 S hnlarge hsmall) hf
  let s := q - cost
  have hcard : Fintype.card (Fin q) = Fintype.card (FullPositions n hn (Fin s)) := by
    rw [positions_add_ordinary (I := Fin s) hn,Fintype.card_fin,Fintype.card_fin]
    change q = q-cost+cost
    exact (Nat.sub_add_cancel hcost).symm
  let name := Fintype.equivOfCardEq hcard
  exact ⟨s,name,released_ordinary hn rfl name⟩

end Reserve

section Patterns

variable {J E : Type*} [Fintype J] [Fintype E]

/-- Rows retained in a support pattern. All special rows are kept,
including copies belonging to either enabled pattern. -/
def retainedRows (e : Fin v ≃ J ⊕ E) (K : Finset J) : Finset (Fin v) :=
  K.map (Function.Embedding.inl.trans e.symm.toEmbedding) ∪
    (Finset.univ : Finset E).map (Function.Embedding.inr.trans e.symm.toEmbedding)

theorem retainedRows_card (e : Fin v ≃ J ⊕ E) (K : Finset J) :
    (retainedRows e K).card ≤ K.card + Fintype.card E := by
  exact (Finset.card_union_le _ _).trans_eq (by simp)

theorem missing_row (e : Fin v ≃ J ⊕ E) (K : Finset J) (i : Fin v) (hi : i ∉ retainedRows e K) :
    ∃ j : J, e i = Sum.inl j ∧ j ∉ K := by
  cases h : e i with
  | inl j =>
    refine ⟨j,rfl,?_⟩
    intro hj
    exact hi (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,hj,by
      change e.symm (Sum.inl j) = i
      rw [← h,e.symm_apply_apply]⟩))
  | inr j =>
    exact (hi (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,by
      change e.symm (Sum.inr j) = i
      rw [← h,e.symm_apply_apply]⟩))).elim

def trim (stars : Fin v → Finset (Fin v)) (S : Finset (Fin v)) (i : Fin v) : Finset (Fin v) :=
  if i ∈ S then stars i else ∅

theorem trim_card (stars : Fin v → Finset (Fin v)) (S : Finset (Fin v)) (i : Fin v) :
    (trim stars S i).card ≤ (stars i).card := by
  by_cases h : i ∈ S <;> simp [trim,h]

theorem trim_sum (stars : Fin v → Finset (Fin v)) (S : Finset (Fin v)) (D : ℕ)
    (hD : ∀ i, (stars i).card ≤ D) : ∑ i, (trim stars S i).card ≤ S.card*D := by
  have he (i) : (trim stars S i).card = if i ∈ S then (stars i).card else 0 := by
    by_cases h : i ∈ S <;> simp [trim,h]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.nsmul_eq_mul] using S.sum_le_card_nsmul (fun i => (stars i).card) D (fun i _ => hD i)

end Patterns

section Export

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

abbrev Pattern (n : ℕ) (I : Type*) := {K : Finset I // K.card ≤ 3*n}

/-- A finite family of genuine sparse layouts, elected before any pulse,
coefficients or angles. At every material test at most 3n ordinary
nonzero coefficients select one member of this family. Both sparse fees
hold for exactly that member and for all of its normalized pivot charts. -/
theorem retained_sparse_inventory [Fintype I] (hn : 9 ≤ n) (e : Fin v ≃ PhysicalVertices n I)
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0) :
    let pos : 0 < n := by omega
    let Δ := extendedDegree (oldDegree n)
    let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
    ∃ stars : Pattern n I → Fin v → Finset (Fin v),
      (∀ K i, (stars K i).card ≤ Δ+1) ∧ (Δ+1 ≤ 846*(Nat.sqrt n+1)) ∧
      (∀ K, ∑ i, (stars K i).card ≤ 6000000000*n*(Nat.sqrt n+1)) ∧
      (∀ (K : Pattern n I) (k : ℕ) (i : Fin k ↪ Fin v) (z : SparsePivotSlots (stars K) i),
        Module.finrank ℝ (SparseWitnessCoordinates ℝ (stars K) i z)+1 ≤ 6000000000*n*(Nat.sqrt n+1)) ∧
      ∀ (enabled : Fin 2 → Prop) (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos) → ℝ),
        (∀ j, c j ≠ 0) → ∀ (name : Fin q ≃ FullPositions n pos I) (receiver : Fin q → Fin 2)
          (D z : Fin q → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
          (V : Fin q → Fin (colors n) → ℝ) (u w : Fin 2 → Fin (count n) → ℝ) (t : Fin q → ℝ),
          unrelatedCount (ordinarySlots name) (fun j => D j*t j) ≤ 3*n →
          let M := tableFormal layout enabled (old c) (fallback c) name receiver D z δ C V u w t
          (M.submatrix e e).IsSymm ∧ ∃ K : Pattern n I, K.val = activeOrdinary name (fun j => D j*t j) ∧
            ∀ i j, j ∉ stars K i → M.submatrix e e i j = 0 := by
  intro pos Δ layout
  obtain ⟨whole,_,hdegree,hsupport⟩ := retained_gram_graph (q := q) pos e l r hl hr
  let split : Fin v ≃ I ⊕ PhysicalVertices n Empty := e.trans splitOrdinary
  let rows (K : Pattern n I) := retainedRows split K.val
  let graph (K : Pattern n I) := trim whole (rows K)
  have hrow (K : Pattern n I) : (rows K).card ≤ 7000003*n := by
    apply (retainedRows_card split K.val).trans
    have h₁ := K.property
    have h₂ := special_card_le pos
    omega
  have hs : Δ+1 ≤ 846*(Nat.sqrt n+1) := closed_star_846 hn
  have bill (K : Pattern n I) : ∑ i, (graph K i).card ≤ 6000000000*n*(Nat.sqrt n+1) := by
    calc
      ∑ i, (graph K i).card ≤ (rows K).card*(846*(Nat.sqrt n+1)) :=
        trim_sum whole (rows K) _ (fun j => (hdegree j).trans hs)
      _ ≤ (7000003*n)*(846*(Nat.sqrt n+1)) := Nat.mul_le_mul_right _ (hrow K)
      _ = 5922002538*n*(Nat.sqrt n+1) := by ring
      _ ≤ 6000000000*n*(Nat.sqrt n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  refine ⟨graph,fun K i => (trim_card whole (rows K) i).trans (hdegree i),hs,bill,
    fun K k i z => (sparseTotalWitnessBudget (K := ℝ) (graph K) i z).trans (bill K),?_⟩
  intro enabled c hc name receiver D z δ C V u w t hsmall M
  let K : Pattern n I := ⟨activeOrdinary name (fun j => D j*t j),(activeOrdinary_card _ _).le.trans hsmall⟩
  obtain ⟨hsym,hfull⟩ := hsupport enabled c hc name receiver D z δ C V u w t
  refine ⟨hsym,K,rfl,?_⟩
  intro i j hj
  by_cases hi : i ∈ rows K
  · exact hfull i j (fun h => hj (by simpa [graph,trim,hi] using h))
  · obtain ⟨o,he,ho⟩ := missing_row split K.val i hi
    have he' : e i = ordinaryVertex o := splitOrdinary.injective he
    change M (e i) (e j) = 0
    rw [he']
    exact actual_ordinary_zero layout enabled c name receiver D z δ C V u w t o ho (e j)

/-- Use the released inventory directly with a family of marked deletion
lists. The finite index can contain duplicated masks or be empty. -/
theorem released_family [Fintype I] {D : Type*} (hn : 0 < n) (hq : q = (n-1).choose 2)
    (name : Fin q ≃ FullPositions n hn I) (C : ℕ) (erased : D → Finset (Fin q))
    (h : ∀ d, (erased d).card ≤ C*n*(Nat.sqrt n+1)) :
    ∀ d, (n+1).choose 2 ≤ ((ordinarySlots name) \ erased d).card + (7000022+C)*n*(Nat.sqrt n+1) :=
  fun d => released_after_deletions hn hq name C (erased d) (h d)

end Export

end CriticalEmbedding.Incidence.FundedInventory
