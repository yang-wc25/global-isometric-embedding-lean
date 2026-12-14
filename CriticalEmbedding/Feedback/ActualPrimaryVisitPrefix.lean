import CriticalEmbedding.Feedback.ActualPrimaryVisitKernel

/-! Form the velocity prefixes of the same installed pair, using the
physical sum over cells at each visit. The resulting kernel increments
are fixed before the delayed return and sum to the prescribed source. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold MeasureTheory Metric Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Convergence Convergence.Smoothing SignedPencils.P04
open scoped Classical ContDiff Topology BigOperators
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000

/-- The prefix of length zero is the empty sum. -/
def registeredActualVisitPrefix (layer : ℕ → X → RegisteredClockPair n) (t : ℕ) (z : X) :
    RegisteredClockPair n := ∑ k ∈ Finset.range t, layer k z

theorem registered_actual_visit_adjacent (layer : ℕ → X → RegisteredClockPair n) :
    let P := registeredActualVisitPrefix layer
    (∀ z, P 0 z = 0) ∧ ∀ i z, layer i z = P (i+1) z - P i z := by
  intro P
  constructor
  · intro z
    simp only [P,registeredActualVisitPrefix,Finset.range_zero,Finset.sum_empty]
  · intro i z
    unfold P registeredActualVisitPrefix
    rw [Finset.sum_range_succ,add_sub_cancel_left]

#print axioms registered_actual_visit_adjacent

/-- An arbitrary prefix uses only the grades of its own terms. Later
visits can have lower differential orders. The bound allows empty
prefixes and zero individual charges. -/
theorem registered_actual_visit_prefix_price {L m t : ℕ}
    (layer : ℕ → X → RegisteredClockPair n) (charge : Fin L → ℝ)
    {d : Pos} {O : Set X} {F : ℝ} (op : IsOpen O) (ht : t ≤ L)
    (nn : ∀ i, 0 ≤ charge i) (total : (∑ i, charge i) ≤ F)
    (each : ∀ i : Fin L, i.val < t → RegisteredClockJet m d O (layer i.val) (charge i)) :
    RegisteredClockJet m d O (registeredActualVisitPrefix layer t) F := by
  let fee := fun k : ℕ => if h : k < L then charge ⟨k,h⟩ else 0
  have all : (∑ i ∈ Finset.range L, fee i) = ∑ i, charge i := by
    rw [← Fin.sum_univ_eq_sum_range fee L]
    exact Finset.sum_congr rfl (fun i _ => by simp only [fee,dif_pos i.isLt])
  have cost : (∑ i ∈ Finset.range t, fee i) ≤ F := by
    refine le_trans ?_ (all.le.trans total)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
    intro i hi _
    dsimp only [fee]
    rw [dif_pos (Finset.mem_range.mp hi)]
    exact nn _
  have paid (k : ℕ) (hk : k ∈ Finset.range t) :
      RegisteredClockJet m d O (layer k) (fee k) := by
    have before := Finset.mem_range.mp hk
    have bound := before.trans_le ht
    dsimp only [fee]
    rw [dif_pos bound]
    exact each ⟨k,bound⟩ before
  have re := ForcingJet.sum op Subset.rfl (Finset.range t)
    (fun k z => (layer k z).1) fee (fun k hk => (paid k hk).1)
  have im := ForcingJet.sum op Subset.rfl (Finset.range t)
    (fun k z => (layer k z).2) fee (fun k hk => (paid k hk).2)
  constructor
  · apply ForcingJet.congr op Subset.rfl (re.increase cost)
    intro z _
    simp only [registeredActualVisitPrefix,Prod.fst_sum]
  · apply ForcingJet.congr op Subset.rfl (im.increase cost)
    intro z _
    simp only [registeredActualVisitPrefix,Prod.snd_sum]

#print axioms registered_actual_visit_prefix_price

section Physical

variable {M Idx : Type*} [Fintype Idx] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

private theorem visit_layer_smooth (U : Idx → ℕ → M → Y)
    (su : ∀ q k, ContMDiff IM 𝓘(ℝ,Y) ∞ (U q k)) (mag : ℝ) (k : ℕ) :
    ContMDiff IM 𝓘(ℝ,Y) ∞ (mag • ∑ q, U q k) :=
  (show ContDiff ℝ ∞ (fun y : Y => mag • y) from contDiff_id.const_smul _).contMDiff.comp
    (contMDiff_finsetSum' (t:=Finset.univ) (f:=fun q => U q k) (fun q _ => su q k))

/-- This is the actual demodulated slot with the visit positions summed
over the selected cells and the elected amplitude applied once. -/
def registeredActualVisitLayer
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slot : Fin W.weight.count)
    (phase : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (U V : Idx → ℕ → M → Y)
    (su : ∀ q k, ContMDiff IM 𝓘(ℝ,Y) ∞ (U q k)) (mag : ℝ) (k : ℕ) :
    X → RegisteredClockPair n :=
  registeredFineSlotVelocity W slot phase wave e
    (mag • ∑ q, U q k) (mag • ∑ q, V q k) (visit_layer_smooth U su mag k)

/-- Reorder the actual finite sum before taking the slot velocity. All
prefixes use one selection of representatives on the original cells. -/
theorem registered_actual_visit_prefix
    (W : MixedPhysicalWeight (ℕ⊕ℕ) n M) (slot : Fin W.weight.count)
    (phase : (ℕ⊕ℕ) → X → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (U V : Idx → ℕ → M → Y)
    (su : ∀ q k, ContMDiff IM 𝓘(ℝ,Y) ∞ (U q k))
    (sv : ∀ q k, ContMDiff IM 𝓘(ℝ,Y) ∞ (V q k))
    (mag : ℝ) (L : ℕ) (F H : M → Y) (sf : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (ef : F = mag • ∑ q, ∑ k ∈ Finset.range L, U q k)
    (eh : H = mag • ∑ q, ∑ k ∈ Finset.range L, V q k) :
    let layer := registeredActualVisitLayer W slot phase wave e U V su mag
    let P := registeredActualVisitPrefix layer
    (∀ z, P 0 z = 0) ∧ (∀ i z, layer i z = P (i+1) z - P i z) ∧
      EqOn (P L) (registeredFineSlotVelocity W slot phase wave e F H sf) e.target := by
  intro layer P
  have adjacent := registered_actual_visit_adjacent layer
  refine ⟨adjacent.1,adjacent.2,?_⟩
  let A := fun i : Fin L => mag • ∑ q, U q i.val
  let B := fun i : Fin L => mag • ∑ q, V q i.val
  have sa (i : Fin L) : ContMDiff IM 𝓘(ℝ,Y) ∞ (A i) := visit_layer_smooth U su mag i.val
  have sb (i : Fin L) : ContMDiff IM 𝓘(ℝ,Y) ∞ (B i) := visit_layer_smooth V sv mag i.val
  have reorder (T : Idx → ℕ → M → Y) :
      (mag • ∑ q, ∑ k ∈ Finset.range L, T q k) =
        ∑ i : Fin L, mag • ∑ q, T q i.val := by
    rw [Finset.sum_comm,Finset.smul_sum]
    exact (Fin.sum_univ_eq_sum_range (fun k => mag • ∑ q, T q k) L).symm
  have ef' : F = ∑ i, A i := ef.trans (reorder U)
  have eh' : H = ∑ i, B i := eh.trans (reorder V)
  let read := registeredFineSlotVelocity W slot phase wave e
  have smooth := contMDiff_finsetSum' (t:=Finset.univ) (f:=A) (fun i _ => sa i)
  have same (a b c f : M → Y) (ha : ContMDiff IM 𝓘(ℝ,Y) ∞ a)
      (hc : ContMDiff IM 𝓘(ℝ,Y) ∞ c) (ac : a = c) (bf : b = f) :
      read a b ha = read c f hc := by
    subst c
    subst f
    rfl
  intro z hz
  have linear := registered_fine_slot_velocity_linear W slot phase wave e he A B sa sb z hz
  change (∑ k ∈ Finset.range L, layer k z) = read F H sf z
  rw [← Fin.sum_univ_eq_sum_range (fun k => layer k z) L,same _ _ _ _ sf smooth ef' eh']
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact linear.1.symm
  · rw [Prod.snd_sum]
    exact linear.2.symm

#print axioms registeredActualVisitLayer
#print axioms registered_actual_visit_prefix

end Physical

section Projection

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- One summand of the fixed source. The two adjacent prefixes are
tied to the same mask, projection and affine coordinate. -/
abbrev RegisteredActualVisitTerm (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d : Pos)
    (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (layer : ℕ → X → RegisteredClockPair n) (i P m : ℕ) (C F T projectionFee : ℝ)
    (term : SchwartzMap X (K →L[ℝ] ℂ)) : Prop :=
  let x := fun y : X => c+(d:ℝ) • y
  let raw := registeredActualVisitRaw j mask
  let prior := registeredActualVisitPrefix layer
  let diff := raw (prior (i+1)) - raw (prior i)
  tsupport (term : X → K →L[ℝ] ℂ) ⊆ x ⁻¹' tsupport mask ∧
    (∀ y (q : K), term y q = diff (x y) (proj (x y) q.val)/2) ∧
    RegisteredActualVisitMoments term P m (registeredActualVisitRawPrice j m C F T) projectionFee ∧
    ∀ other : SchwartzMap X (K →L[ℝ] ℂ),
      (∀ y (q : K), other y q = diff (x y) (proj (x y) q.val)/2) → other = term

/-- The whole list of increments sums to the prescribed Schwartz map.
The extension by zero fixes the meaning of out-of-range terms. -/
abbrev RegisteredActualVisitDecomposition (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d : Pos)
    (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (layer : ℕ → X → RegisteredClockPair n) (seed : SchwartzMap X (K →L[ℝ] ℂ))
    {L : ℕ} (P m : Fin L → ℕ) (C F projectionFee : Fin L → ℝ) (charge : Fin L → Fin L → ℝ) : Prop :=
  ∃ inc : ℕ → SchwartzMap X (K →L[ℝ] ℂ),
    (∀ i : Fin L, RegisteredActualVisitTerm K j c d mask proj layer i.val (P i) (m i)
      (C i) (F i) (charge i i) (projectionFee i) (inc i.val)) ∧
    (∀ i, L ≤ i → inc i = 0) ∧ (∑ i ∈ Finset.range L, inc i) = seed

/-- The charge in row i is evaluated at the differential order requested
for that increment. The only inputs used from earlier layers are their
zeroth moments. Every positive weight is taken from layer i itself. -/
theorem registered_actual_visit_decomposition (K : Submodule ℝ S)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (c : X) (d d₂ : Pos) (width : (d₂:ℝ) ≤ 2*(d:ℝ))
    (U : Set X) (op : IsOpen U) (mask : X → ℝ) (proj : X → S →L[ℝ] S)
    (compact : HasCompactSupport mask) (guard : tsupport mask ⊆ U)
    (layer : ℕ → X → RegisteredClockPair n) (clock : X → RegisteredClockPair n)
    {L : ℕ} (finish : EqOn (registeredActualVisitPrefix layer L) clock U)
    (seed : SchwartzMap X (K →L[ℝ] ℂ))
    (P m : Fin L → ℕ) (C F projectionFee : Fin L → ℝ) (charge : Fin L → Fin L → ℝ)
    (nn : ∀ i k, 0 ≤ charge i k) (total : ∀ i, (∑ k, charge i k) ≤ F i)
    (cut : ∀ i, ForcingJet (m i) d U U mask (C i))
    (moving : ∀ i, ForcingJet (m i) d U U proj (projectionFee i))
    (visit : ∀ i k : Fin L, k.val ≤ i.val → ∀ p ≤ P i, ∀ R : ℝ, 0 < R →
      ∀ O : Set X, IsOpen O → O ⊆ U →
      (p = 0 ∨ ∀ z ∈ O, R ≤ ‖(d₂:ℝ)⁻¹ • (z-c)‖) →
      RegisteredClockJet (m i) d O (layer k.val) (charge i k/R^p)) :
    let x := fun y : X => c+(d:ℝ) • y
    (∀ y (q : K), seed y q = registeredActualVisitRaw j mask clock (x y) (proj (x y) q.val)/2) →
    RegisteredActualVisitDecomposition K j c d mask proj layer seed P m C F projectionFee charge := by
  classical
  intro x read
  let A := registeredActualVisitPrefix layer
  have adjacent := registered_actual_visit_adjacent layer
  have entries (i : Fin L) : ∃ term : SchwartzMap X (K →L[ℝ] ℂ),
      RegisteredActualVisitTerm K j c d mask proj layer i.val (P i) (m i) (C i) (F i)
        (charge i i) (projectionFee i) term := by
    have plain (k : Fin L) (hk : k.val ≤ i.val) :
        RegisteredClockJet (m i) d U (layer k.val) (charge i k) := by
      simpa only [pow_zero,div_one] using
        visit i k hk 0 (Nat.zero_le _) 1 one_pos U op Subset.rfl (Or.inl rfl)
    have partialPrice (t : ℕ) (ht : t ≤ i.val+1) :
        RegisteredClockJet (m i) d U (A t) (F i) :=
      registered_actual_visit_prefix_price layer (charge i) op (ht.trans i.isLt)
        (nn i) (total i) (fun k hk => plain k (Nat.le_of_lt_succ (hk.trans_le ht)))
    exact registered_actual_visit_increment K j c d d₂ width U op mask proj
      (A i.val) (A (i.val+1)) (layer i.val) compact guard (cut i) (moving i)
      (partialPrice i.val (Nat.le_succ _)) (partialPrice (i.val+1) le_rfl)
      (fun z _ => adjacent.2 i.val z) (visit i i le_rfl)
  choose term paid using entries
  let inc := fun i : ℕ => if h : i < L then term ⟨i,h⟩ else 0
  have stored (i : Fin L) : RegisteredActualVisitTerm K j c d mask proj layer i.val
      (P i) (m i) (C i) (F i) (charge i i) (projectionFee i) (inc i.val) := by
    dsimp only [inc]
    rw [dif_pos i.isLt]
    exact paid i
  refine ⟨inc,stored,?_,?_⟩
  · intro i hi
    dsimp only [inc]
    rw [dif_neg (not_lt.mpr hi)]
  have sum := registered_actual_visit_telescope K j c d mask proj L A clock
    (fun z _ => adjacent.1 z) (fun _ hz => finish (guard hz)) inc seed
    (fun i hi => (stored ⟨i,hi⟩).2.1) read
  apply DFunLike.ext
  intro y
  apply ContinuousLinearMap.ext
  intro q
  rw [SchwartzMap.sum_apply,ContinuousLinearMap.sum_apply]
  exact sum y q

#print axioms registered_actual_visit_decomposition

end Projection

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
