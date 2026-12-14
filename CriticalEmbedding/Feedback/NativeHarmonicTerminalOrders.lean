import CriticalEmbedding.Feedback.PrimaryHermiteBudget
import CriticalEmbedding.Convergence.NativeHarmonicSlotMoments

/-!
# Both coordinates of a purchased terminal rectangle

The reserve adds radial suprema, but each nonterminal request includes
the preceding order as a radial index. This pays the derivative
coordinate of the next request as well. Inserting the identity slots
in the fine schedule costs at most two of the seven spare indices.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Metric Manifold IsManifold
open CriticalEmbedding.Convergence
open scoped Classical ContDiff BigOperators NNReal

local notation "Slots" => (ℕ → ℕ → Finset (ℕ × ℕ))

/-- The next grade dominates both coordinates. This also holds if
an identity pair is added to each slot set, but the input grade
continues to be computed from the original slots. -/
theorem native_primary_request_step (ids : Slots) (J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let g := registeredPrimaryOrder ids extra 7 J
    let old := registeredPrimaryRequest ids extra (g ℓ)
    let slots := fun a b => insert (a,b) (ids a b)
    old.sup Prod.fst + 7 ≤ g (ℓ+1) ∧ old.sup Prod.snd ≤ g (ℓ+1) ∧
      ∀ q ≤ g ℓ,
      let rect := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) q
      rect.sup Prod.fst ≤ g (ℓ+1) ∧ rect.sup Prod.snd ≤ g (ℓ+1) := by
  intro extra g previous slots
  let K := g (ℓ+1)
  have once := (registered_primary_orders ids extra 7 J (ℓ+1)).2.2 0 (Nat.succ_pos _)
  have spare : g ℓ + 7 ≤ g (ℓ+1) := by
    simpa only [g,Nat.sub_zero,Nat.add_sub_cancel] using once.2.2.1
  have limits : previous.sup Prod.fst + 7 ≤ g (ℓ+1) ∧ previous.sup Prod.snd ≤ g (ℓ+1) := by
    simpa only [previous,g,Nat.sub_zero,Nat.add_sub_cancel] using And.intro once.1 once.2.1
  have old : previous ⊆ Finset.Iic (K,K) := by
    intro z hz
    apply Finset.mem_Iic.mpr
    exact ⟨(Finset.le_sup (f:=Prod.fst) hz).trans
      ((Nat.le_add_right _ 7).trans limits.1),
      (Finset.le_sup (f:=Prod.snd) hz).trans limits.2⟩
  have lift (u v : ℕ × ℕ) (le : u ≤ v) (size : v ≤ (K,K))
      (paid : ((Finset.Iic v).biUnion fun p => ids p.1 p.2) ⊆ previous) :
      ((Finset.Iic u).biUnion fun p => slots p.1 p.2) ⊆ Finset.Iic (K,K) := by
    intro z hz
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp hz
    have top : p ≤ v := (Finset.mem_Iic.mp hp).trans le
    rcases Finset.mem_insert.mp h with same|stored
    · rw [same]
      exact Finset.mem_Iic.mpr (top.trans size)
    exact old (paid (Finset.mem_biUnion.mpr ⟨p,Finset.mem_Iic.mpr top,stored⟩))
  refine ⟨limits.1,limits.2,?_⟩
  intro q hq rect
  have one : g ℓ+1 ≤ K := (Nat.add_le_add_left (by decide : 1 ≤ 7) _).trans spare
  have two : g ℓ+2 ≤ K := (Nat.add_le_add_left (by decide : 2 ≤ 7) _).trans spare
  have within : rect ⊆ Finset.Iic (K,K) := by
    dsimp only [rect,registeredPrimaryRequest]
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact lift (q+2,q+1) (g ℓ+2,g ℓ+1) ⟨Nat.add_le_add_right hq _,Nat.add_le_add_right hq _⟩
        ⟨two,one⟩ (fun _ hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz))
    · exact lift (q+1,q+2) (g ℓ+1,g ℓ+2) ⟨Nat.add_le_add_right hq _,Nat.add_le_add_right hq _⟩
        ⟨one,two⟩ (fun _ hz => Finset.mem_union_left _ (Finset.mem_union_right _ hz))
    intro z hz
    exact Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hz).trans
      ⟨hq.trans ((Nat.le_add_right _ 1).trans one),(Nat.add_le_add_right hq 1).trans one⟩)
  exact ⟨Finset.sup_le fun _ hz => (Finset.mem_Iic.mp (within hz)).1,
    Finset.sup_le fun _ hz => (Finset.mem_Iic.mp (within hz)).2⟩

#print axioms native_primary_request_step

private theorem native_primary_preceding_entry (ids : Slots) (J ℓ : ℕ) (i : Fin ℓ) :
    let g := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
    let table := registeredPrimaryRectangles ids 7 J ℓ
    let t := ℓ-(i.val+1)
    (g (t+1),g (t+1)+1) ∈ table i.castSucc := by
  intro g table t
  have same : ℓ-i.val = t+1 := by dsimp only [t]; omega
  dsimp only [table,registeredPrimaryRectangles,Fin.val_castSucc]
  rw [same]
  exact Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)

/-- At positive depth the preceding entry contains the exact order
needed by the last one. This is an assertion about two *different*
indices of the same preselected table. -/
theorem native_primary_terminal_reserve (ids : Slots) (J ℓ : ℕ) :
    let extra := registeredPrimarySectionSlots ids
    let g := registeredPrimaryOrder ids extra 7 J
    let table := registeredPrimaryRectangles ids 7 J (ℓ+1)
    let prior := table (Fin.last ℓ).castSucc
    let last := table (Fin.last (ℓ+1))
    let K := registeredPrimaryReserve ids 7 J (ℓ+1)
    let slots := fun a b => insert (a,b) (ids a b)
    last = registeredPrimaryRequest ids extra J ∧ (g 1,g 1+1) ∈ prior ∧
      g 1 ≤ prior.sup Prod.fst ∧ prior.sup Prod.fst ≤ K ∧
      last.sup Prod.fst + 7 ≤ g 1 ∧ last.sup Prod.snd ≤ g 1 ∧
      ∀ q ≤ J,
      let rect := registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) q
      rect.sup Prod.fst ≤ g 1 ∧ rect.sup Prod.snd ≤ g 1 := by
  intro extra g table prior last K slots
  have tail : last = registeredPrimaryRequest ids extra J := by
    dsimp only [last,table,registeredPrimaryRectangles,Fin.val_last]
    rw [Nat.sub_self] <;> rfl
  have entry : (g 1,g 1+1) ∈ prior := by
    have hp := native_primary_preceding_entry ids J (ℓ+1) (Fin.last ℓ)
    simpa only [prior,table,g,extra,Fin.val_last,Nat.sub_self,Nat.zero_add] using hp
  have before : g 1 ≤ prior.sup Prod.fst := Finset.le_sup (f:=Prod.fst) entry
  have paid : prior.sup Prod.fst ≤ K := Finset.single_le_sum
    (f:=fun i => (table i).sup Prod.fst) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (Fin.last ℓ).castSucc)
  refine ⟨tail,entry,before,paid,?_⟩
  rw [tail]
  exact native_primary_request_step ids J 0

#print axioms native_primary_terminal_reserve

/-- All requests after the first can share the original reserve.
Each maximum is assigned to a different earlier radial entry. This
uses the old grades, even for requests with the inserted singletons. -/
theorem native_primary_reserved_sum (ids : Slots) (J ℓ : ℕ)
    (q : Fin ℓ → ℕ) (rect : Fin ℓ → Finset (ℕ × ℕ)) :
    let g := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
    let slots := fun a b => insert (a,b) (ids a b)
    (∀ i, q i ≤ g (ℓ-(i.val+1))) →
    (∀ i, rect i ⊆ registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) (q i)) →
    (∑ i, max ((rect i).sup Prod.fst) ((rect i).sup Prod.snd)) ≤
      registeredPrimaryReserve ids 7 J ℓ := by
  intro g slots grade subset
  let table := registeredPrimaryRectangles ids 7 J ℓ
  let charge := fun i => (table i).sup Prod.fst
  have same : registeredPrimaryReserve ids 7 J ℓ = (∑ i : Fin ℓ, charge i.castSucc) +
      charge (Fin.last ℓ) := Fin.sum_univ_castSucc charge
  rw [same]
  refine le_trans ?_ (Nat.le_add_right _ (charge (Fin.last ℓ)))
  refine Finset.sum_le_sum ?_
  intro i _
  let t := ℓ-(i.val+1)
  have cover := (native_primary_request_step ids J t).2.2 (q i) (grade i)
  have hit := native_primary_preceding_entry ids J ℓ i
  have next : g (t+1) ≤ charge i.castSucc := Finset.le_sup (f:=Prod.fst) hit
  refine le_trans (max_le ?_ ?_) next
  · exact le_trans (Finset.sup_mono (subset i)) cover.1
  · exact le_trans (Finset.sup_mono (subset i)) cover.2

#print axioms native_primary_reserved_sum

variable {n stage : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- The same budget fixes a single unit of angular loss before the
amplitude and the failing state. Both coordinate bounds apply to any
subtable of the final request. -/
theorem RegisteredHermiteBudget.native_terminal_slot_rate
    {ids : Slots} {J ℓ dim upper material degree : ℕ} {power : Pos}
    {par : PhysicalFeedbackParameters n stage}
    (paid : RegisteredHermiteBudget ids 7 J (ℓ+1) par dim power upper material degree) :
    let slots := fun a b => insert (a,b) (ids a b)
    let K := registeredPrimaryReserve ids 7 J (ℓ+1)
    let N := (exists_nat_gt ((blockExponent stage/640)/par.β)).choose
    K < N ∧ ∀ q ≤ J, ∀ (rect : Finset (ℕ × ℕ)),
    rect ⊆ registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) q →
    let p := rect.sup Prod.fst
    let m := rect.sup Prod.snd
    p ≤ K ∧ m ≤ K ∧ p+1 ≤ N ∧ m+1 ≤ N ∧ (p:ℝ)*par.β < par.η ∧
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (A : ℝ) (c z : X),
    RegisteredActualSlotMomentBound site par A (blockExponent stage+2*par.β) c z →
    let h := site.amplitude
    let mesh := Real.sqrt (h^(blockExponent stage))
    let d : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let R := 2 * max 1 ((radius+dist z c)/(registeredPrimaryWidth d:ℝ))
    ∀ (order : ℕ) (a b fee : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ fee → ∀ source : ForcingSeedRate,
      let price := source.value h site.δ (par.β+par.η) order
      (nativeHarmonicFirstRate source p m H a b fee 1).Pays h site.δ (par.β+par.η) order
        (R^p*((2:ℝ)^m*(a*price+b*price)*fee/2)) := by
  intro slots K N
  have early : (K:ℝ)*par.β < par.η := paid.2.2.2.2.1
  have gap : par.η < blockExponent stage/640 := by
    have det := par.determinant_loss
    unfold physicalFeedbackMargin at det
    have nn : 0 ≤ 2*(n:ℝ)*par.β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) par.beta_pos.le
    linarith only [det,nn,blockExponent_pos stage]
  have high : blockExponent stage/640 < (N:ℝ)*par.β :=
    (div_lt_iff₀ par.beta_pos).mp (exists_nat_gt ((blockExponent stage/640)/par.β)).choose_spec
  have small : K < N :=
    Nat.cast_lt.mp (lt_of_mul_lt_mul_right ((early.trans gap).trans high) par.beta_pos.le)
  refine ⟨small,?_⟩
  intro q hq rect sub p m
  obtain ⟨_,_,first,last,_,_,available⟩ := native_primary_terminal_reserve ids J ℓ
  obtain ⟨powers,order⟩ := available q hq
  have hp : p ≤ K := le_trans (Finset.sup_mono sub) (powers.trans (first.trans last))
  have hm : m ≤ K := le_trans (Finset.sup_mono sub) (order.trans (first.trans last))
  have reserve : (p:ℝ)*par.β < par.η :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) par.beta_pos.le).trans_lt early
  refine ⟨hp,hm,Nat.succ_le_of_lt (hp.trans_lt small),Nat.succ_le_of_lt (hm.trans_lt small),reserve,?_⟩
  intro site A c z slot h mesh d A₀ factor radius H R order
  have cost : (p:ℝ)*par.β ≤ ((1:ℝ≥0):ℝ)*(par.β+par.η) := by
    rw [NNReal.coe_one,one_mul]
    exact reserve.le.trans (le_add_of_nonneg_left par.beta_pos.le)
  exact (native_harmonic_slot_moments site par A c z slot).2.2 p m order 1 cost

#print axioms RegisteredHermiteBudget.native_terminal_slot_rate

/-- A group of visits can use one angular loss. The maximizing index
is selected only to prove the estimate. Neither that index nor any
center or anchor occurs in the resulting coefficient. -/
theorem RegisteredHermiteBudget.native_terminal_group_charge
    {ids : Slots} {J ℓ dim upper material degree : ℕ} {power : Pos}
    {par : PhysicalFeedbackParameters n stage}
    (paid : RegisteredHermiteBudget ids 7 J (ℓ+1) par dim power upper material degree)
    (q : Fin (ℓ+1) → ℕ) (rect : Fin (ℓ+1) → Finset (ℕ × ℕ)) :
    let g := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) 7 J
    let slots := fun a b => insert (a,b) (ids a b)
    (∀ i, q i ≤ g (ℓ+1-(i.val+1))) →
    (∀ i, rect i ⊆ registeredPrimaryRequest slots (registeredPrimarySectionSlots slots) (q i)) →
    let powers := fun i => (rect i).sup Prod.fst
    let p := ∑ i, powers i
    let m := ∑ i, (rect i).sup Prod.snd
    let K := registeredPrimaryReserve ids 7 J (ℓ+1)
    p ≤ K ∧ m ≤ K ∧ (p:ℝ)*par.β < par.η ∧
    ∀ (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (A : ℝ) (c z : Fin (ℓ+1) → X),
    (∀ i, RegisteredActualSlotMomentBound site par A (blockExponent stage+2*par.β) (c i) (z i)) →
    let h := site.amplitude
    let mesh := Real.sqrt (h^(blockExponent stage))
    let d : Pos := ⟨Real.sqrt (h^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas
      ⟨site.window,site.closed,site.inside⟩).choose_spec.2.choose
    let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
    let radius := 2*(A₀*((2*((n:ℝ)+1))*mesh))
    let H := 1+(4*A₀+2*A*factor)*((n:ℝ)+1)+2*Real.sqrt (n:ℝ)
    let R := fun i => 2 * max 1 ((radius+dist (z i) (c i))/(registeredPrimaryWidth d:ℝ))
    let product := ∏ i, R i ^ powers i
    product ≤ (2*H)^p*h^(-par.η) ∧
    ∀ (order : ℕ) (a b fee : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ fee → ∀ source : ForcingSeedRate,
      let price := source.value h site.δ (par.β+par.η) order
      (nativeHarmonicFirstRate source p m H a b fee 1).Pays h site.δ (par.β+par.η) order
        (product*((2:ℝ)^m*(a*price+b*price)*fee/2)) := by
  intro g slots grade subset powers p m K
  have total := native_primary_reserved_sum ids J (ℓ+1) q rect grade subset
  have hp : p ≤ K := by
    refine le_trans ?_ total
    exact Finset.sum_le_sum (fun i _ => le_max_left _ _)
  have hm : m ≤ K := by
    refine le_trans ?_ total
    exact Finset.sum_le_sum (fun i _ => le_max_right _ _)
  have paidPower : (p:ℝ)*par.β < par.η :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) par.beta_pos.le).trans_lt paid.2.2.2.2.1
  refine ⟨hp,hm,paidPower,?_⟩
  intro site A c z used h mesh d A₀ factor radius H R product
  obtain ⟨i,_,largest⟩ := Finset.exists_max_image Finset.univ R ⟨0,Finset.mem_univ _⟩
  have nn (j) : 0 ≤ R j := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left _ _))
  have high : product ≤ R i ^ p := by
    unfold p
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (nn j) _)
      (fun j hj => pow_le_pow_left₀ (nn j) (largest j hj) _)
  have slot := native_harmonic_slot_moments site par A (c i) (z i) (used i)
  constructor
  · have ok : 0 ≤ H := zero_le_one.trans slot.1
    exact (high.trans (slot.2.1 p)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg paidPower.le))
      (pow_nonneg (mul_nonneg (by norm_num) ok) _))
  intro order a b fee na nb nf source price
  have cost : (p:ℝ)*par.β ≤ ((1:ℝ≥0):ℝ)*(par.β+par.η) := by
    rw [NNReal.coe_one,one_mul]
    exact paidPower.le.trans (le_add_of_nonneg_left par.beta_pos.le)
  have useSlot := slot.2.2 p m order 1 cost a b fee na nb nf source
  have positive : 0 ≤ price :=
    source.value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _
  have factorNN : 0 ≤ (2:ℝ)^m*(a*price+b*price)*fee/2 := by positivity
  exact useSlot.down (mul_nonneg (Finset.prod_nonneg (fun j _ => pow_nonneg (nn j) _)) factorNN)
    (mul_le_mul_of_nonneg_right high factorNN)

#print axioms RegisteredHermiteBudget.native_terminal_group_charge

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
