import CriticalEmbedding.Convergence.PhysicalAppendedCubic

/-! If the three actual placements have a source witness in *every*
neighbourhood, the two original physical alphabets suffice on the
observation set itself. This does not apply to mere room containment. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

/-- A finite list of closed supports cannot introduce a new letter
arbitrarily near a set that misses every carrier of that letter. -/
private theorem open_preserving (A : Weight) (B : Set M) :
    ∃ O : Set M, IsOpen O ∧ B ⊆ O ∧ A.occupiedLetters O ⊆ A.occupiedLetters B := by
  let body := fun a ↦ tsupport (A.weight.realField a) ∪ tsupport (A.weight.imagField a)
  let keep := fun a ↦ {y : M | y ∈ body a → ∃ x ∈ B, x ∈ body a}
  have opened (a : Fin A.weight.count) : IsOpen (keep a) := by
    by_cases hit : ∃ x ∈ B, x ∈ body a
    · have eq : keep a = univ := Set.eq_univ_of_forall (fun _ _ ↦ hit)
      rw [eq]
      exact isOpen_univ
    · have eq : keep a = (body a)ᶜ := by
        ext y
        exact ⟨fun h hy ↦ hit (h hy),fun h hy ↦ (h hy).elim⟩
      rw [eq]
      exact ((isClosed_tsupport _).union (isClosed_tsupport _)).isOpen_compl
  refine ⟨⋂ a, keep a,isOpen_iInter_of_finite opened,?_,?_⟩
  · intro x hx
    exact Set.mem_iInter.mpr fun _ hit ↦ ⟨x,hx,hit⟩
  · intro l hl
    obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨_,y,hy,active⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Set.mem_iInter.mp hy a) active⟩,letter⟩

variable [Fintype L] [DecidableEq L]

/-- The output label is tested inside an open set in which neither input
can gain any letter relative to the original observation set B. -/
theorem local_predecessors (live : Site) (U W C : Weight) (i : Fin 3)
    (prior : i.val < 2) (first : U.hasLetterOrder 1)
    (second : 1 ≤ i.val → W.hasLetterOrder 2)
    (uses : live.uses C (live.forcing U W U i)) (B : Set M) :
    C.occupiedLetters B ⊆ U.occupiedLetters B ∪ W.occupiedLetters B := by
  obtain ⟨R,opR,subR,old⟩ := open_preserving U B
  obtain ⟨T,opT,subT,freshLetters⟩ := open_preserving W B
  let p := U.occupiedLetters B ∪ W.occupiedLetters B
  have left : U.occupiedLetters R ⊆ p := fun _ h ↦ Finset.mem_union.mpr (Or.inl (old h))
  have right : W.occupiedLetters T ⊆ p := fun _ h ↦ Finset.mem_union.mpr (Or.inr (freshLetters h))
  intro l hl
  obtain ⟨a,ha,letter⟩ := Finset.mem_biUnion.mp hl
  obtain ⟨_,x,hx,active⟩ := Finset.mem_filter.mp ha
  obtain ⟨b,pos⟩ := live.atlas.part.exists_pos_of_mem (mem_univ x)
  let e := live.chart b
  have hit : x ∈ e.source := live.atlas.subordinate b (subset_tsupport (live.atlas.part b) pos.ne')
  let O := e.target ∩ (e.symm : X → M) ⁻¹' (R ∩ T)
  have op : IsOpen O := e.isOpen_inter_preimage_symm (opR.inter opT)
  have here : e x ∈ O := ⟨e.map_source hit,by
    change e.symm (e x) ∈ R ∩ T
    rw [e.left_inv hit]
    exact ⟨subR hx,subT hx⟩⟩
  have word := grid_returned_label live C U W U i p b O (uses b O op inter_subset_left)
    (fun y hy u ↦ U.velocity_of_occupiedLetters first live b y u R hy.2.1 left)
    (fun hi y hy u ↦ W.velocity_of_occupiedLetters (second hi) live b y u T hy.2.2 right)
    (fun bad ↦ by omega) (e x) here a (by
      change e.symm (e x) ∈ _
      rw [e.left_inv hit]
      exact active)
  exact (integerPrimaryWords_support_mass word).1 letter


/-- The old secondary and tertiary fields, and the separate cubic correction,
do not bring a new letter to the observation, even at support boundaries. -/
theorem local_appended_palette (live : Site) (U V Z A C : Weight)
    (first : U.hasLetterOrder 1) (second : V.hasLetterOrder 2)
    (quad : live.uses V (live.forcing U U U 0))
    (cubic : live.uses Z (live.forcing U V U 1))
    (reply : live.uses C (live.forcing U (secondary A) U 1)) (B : Set M) :
    occupiedFeedbackPalette U (V.appendModes (secondary A)) (Z.appendModes C) 2 B =
      U.occupiedLetters B ∪ (secondary A).occupiedLetters B := by
  have fresh : (secondary A).hasLetterOrder 2 := by
    intro i
    let a : Key := .inr i.val
    have one : (secondary A).label i ∈ integerPrimaryWords {a} 1 :=
      integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
        (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))
    refine ⟨{a},?_⟩
    simpa only [add_zero] using integerPrimaryWords_add one (integerPrimaryWords_zero_mem {a} 1)
  have v := local_predecessors live U U V 0 (by decide) first
    (fun h ↦ False.elim ((by decide : ¬1 ≤ (0:Fin 3).val) h)) quad B
  have z := local_predecessors live U V Z 1 (by decide) first (fun _ ↦ second) cubic B
  have c := local_predecessors live U (secondary A) C 1 (by decide) first (fun _ ↦ fresh) reply B
  rw [appended_palette]
  unfold occupiedFeedbackPalette
  rw [if_pos (by decide : 1 ≤ (2:Fin 3).val),if_pos (by decide : 2 ≤ (2:Fin 3).val)]
  have prior : V.occupiedLetters B ⊆ U.occupiedLetters B := v.trans (Finset.union_subset
    (Finset.Subset.refl _) (Finset.Subset.refl _))
  have last : Z.occupiedLetters B ⊆ U.occupiedLetters B :=
    z.trans (Finset.union_subset (Finset.Subset.refl _) prior)
  rw [Finset.union_eq_left.mpr prior,Finset.union_eq_left.mpr last,← Finset.union_assoc]
  exact Finset.union_eq_left.mpr c

/-- No enlargement to the previous partition or multiplication by the
number of cubic slots. Only modes actually meeting the very same room count. -/
theorem local_appended_count {Cut : Type*} [Fintype Cut] {live : Site} {U V Z A C : Weight}
    (G : RegisteredGridSpectrum live U (V.appendModes (secondary A)) (Z.appendModes C) 2 Cut)
    (cover : MixedPrimaryCover live U) (second : V.hasLetterOrder 2)
    (quad : live.uses V (live.forcing U U U 0))
    (cubic : live.uses Z (live.forcing U V U 1))
    (reply : live.uses C (live.forcing U (secondary A) U 1))
    (room : Cut → Set M)
    (actual : ∀ c, G.palette c ⊆ occupiedFeedbackPalette U (V.appendModes (secondary A))
      (Z.appendModes C) 2 (room c))
    (slots : Finset (Fin G.count)) (cells : Finset Cut)
    (used : ∀ a ∈ slots, mixedGridCell G.labels a ∈ cells)
    (K : ℕ) (cap : ∀ c ∈ cells, (U.occupiedModes (room c)).card +
      (A.occupiedModes (room c)).card ≤ K) :
    slots.card ≤ cells.card*(1+2*K)^4 := by
  have fresh : (secondary A).hasLetterOrder 1 := by
    intro i
    let a : Key := .inr i.val
    exact ⟨{a},integerPrimaryWords_of_letter ((mem_integerPrimaryLetters _ _).2
      (Or.inr ⟨a,Finset.mem_singleton_self a,Or.inl rfl⟩))⟩
  refine G.count_over_rooms (K:=K) slots cells used ?_
  intro c hc
  have early := U.occupiedLetters_bound cover.hasLetterOrder (room c)
  have extra := (secondary A).occupiedLetters_bound fresh (room c)
  rw [Nat.mul_one] at early extra
  have full := actual c
  rw [local_appended_palette live U V Z A C cover.hasLetterOrder second quad cubic reply] at full
  exact (Finset.card_le_card full).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add early extra).trans (cap c hc)))

#print axioms local_predecessors
#print axioms local_appended_palette
#print axioms local_appended_count

end CriticalEmbedding.Convergence.FreshRegister
end
