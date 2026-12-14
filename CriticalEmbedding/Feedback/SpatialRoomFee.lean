import CriticalEmbedding.Feedback.SpatialRoomMultiplicity
import CriticalEmbedding.Feedback.SpatialQuadraticRawFee

/-! Pay the quadratic sums on the full physical support of the
selected packets. Each charge comes from the same real clock and
the same raw motion and strain defect at every observation. -/

noncomputable section
open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

namespace RegisteredGridSpectrum

variable {idx M Cut : Type*} {n : ℕ} [Fintype Cut] [DecidableEq Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M]
  {L : MixedPhysicalSite Letter idx n M} {U : MixedPhysicalWeight Letter n M}
  (G : RegisteredGridSpectrum L U U U 0 Cut)

/-- The actual source pays its two untransported numbers once. A
zero observation incurs no charge even within an enlarged ball. -/
def expandedPacketPrice (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (m : ℕ) (K : ℝ≥0) (data : QuarticComponentData n idx G.count) (a : Fin G.count) : Prop :=
  let c := mixedGridCell G.labels a
  ∃ d₀ speed total : ℝ, data.wavelength a = d₀ ∧ L.δ ≤ d₀ ∧ 0 ≤ speed ∧ 0 ≤ total ∧
    speed ≤ (K:ℝ)*L.amplitude^(-(1/64:ℝ)) ∧ total ≤ (K:ℝ)*L.amplitude^(73/64:ℝ) ∧
    ∀ b z, z ∈ L.obs b →
      (data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) ∨
      ((tsupport (G.partition c)).Nonempty ∧
        L.chart (G.origin c) ((L.chart b).symm z) ∈ closedBall
          (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh) ∧
        data.packetValue b z a = packetTransitionPrice (L.transition m) (m+2)*
          ((max 1 (L.δ/d₀))^(m+2)*((max 1 (d₀/d₀))^(m+3)*speed/d₀)) ∧
        ∀ k ≤ m, data.packetError b z k a =
          packetTransportPrice (L.transition m) k*(max 1 ((L.δ/d₀)^k)*total))

/-- Feed a signed, registered primary solve into the enlarged bill.
The producer's local data may occur at several orientations. The
equality of both price columns transfers the actual table, while its
own support condition supplies the common closed-ball test. -/
theorem expanded_price_of_packet (o : idx → CriticalEmbedding.E n) (mesh : Pos)
    (index : Cut → Fin n → ℤ) (m : ℕ) (K : ℝ≥0)
    (data raw : QuarticComponentData n idx G.count) (a : Fin G.count)
    (field : QuarticModeField n M) (y speed total : ℝ)
    (fine : y ≤ L.exponent) (clock : data.wavelength a = (Real.sqrt (L.amplitude^y))^2)
    (left : 0 ≤ speed) (right : 0 ≤ total)
    (motion : speed ≤ (K:ℝ)*L.amplitude^(-(1/64:ℝ)))
    (residual : total ≤ (K:ℝ)*L.amplitude^(73/64:ℝ))
    (same : ∀ b z, data.packetValue b z a = raw.packetValue b z a ∧
      ∀ k, data.packetError b z k a = raw.packetError b z k a) :
    let c := mixedGridCell G.labels a
    let e := L.chart (G.origin c)
    let ball := closedBall (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh)
    let d₀ := (Real.sqrt (L.amplitude^y))^2
    e.symm '' G.body c ⊆ tsupport (G.partition c) →
    ball ⊆ e.target → tsupport (G.partition c) ⊆ e.symm '' ball →
    tsupport field.realField ∪ tsupport field.imagField ⊆ e.symm '' ball →
    (∀ b z, (L.chart b).symm z ∉ tsupport (G.partition c) ∪
      (tsupport field.realField ∪ tsupport field.imagField) →
      data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0) →
    (∀ b z, (raw.packetValue b z a = 0 ∧ ∀ k ≤ m, raw.packetError b z k a = 0) ∨
      (raw.packetValue b z a = packetTransitionPrice (L.transition m) (m+2)*
        ((max 1 (L.δ/d₀))^(m+2)*((max 1 (d₀/d₀))^(m+3)*speed/d₀)) ∧
       ∀ k ≤ m, raw.packetError b z k a =
         packetTransportPrice (L.transition m) k*(max 1 ((L.δ/d₀)^k)*total))) →
    G.expandedPacketPrice o mesh index m K data a := by
  intro c e ball d₀ back target chart placed off invoice
  have wide : L.δ ≤ d₀ := by
    unfold d₀
    rw [Real.sq_sqrt (Real.rpow_nonneg L.positive.le _)]
    exact Real.rpow_le_rpow_of_exponent_ge L.positive L.small fine
  have selected : mixedGridLabel G.labels a ∈ selectedReturnWordSet (G.palette c) 2
      (G.body c) (L.forcing U U U 0 (G.origin c)) := (mixedGridIndex G.labels a).2.property
  obtain ⟨_,_,_,w,hw,_⟩ := selectedReturnWordSet_spec selected
  refine ⟨d₀,speed,total,clock,wide,left,right,motion,residual,?_⟩
  intro b z _
  by_cases hit : (L.chart b).symm z ∈ tsupport (G.partition c) ∪
      (tsupport field.realField ∪ tsupport field.imagField)
  · obtain ⟨p,hp,eq⟩ := union_subset chart placed hit
    have inside : e ((L.chart b).symm z) ∈ ball := by
      rw [← eq,e.right_inv (target hp)]
      exact hp
    rcases invoice b z with ⟨zero,flat⟩ | ⟨value,fee⟩
    · exact Or.inl ⟨(same b z).1.trans zero,fun k hk ↦ ((same b z).2 k).trans (flat k hk)⟩
    · exact Or.inr ⟨⟨e.symm w,back ⟨w,hw,rfl⟩⟩,inside,(same b z).1.trans value,
        fun k hk ↦ ((same b z).2 k).trans (fee k hk)⟩
  · exact Or.inl (off b z hit)

#print axioms expanded_price_of_packet

/-- The original active table is used without changing any price to
zero outside the smaller partition. The same active set covers all
comparison orders, including packets with zero value but nonzero error. -/
theorem expanded_quadratic_bill (cover : MixedPrimaryCover L U)
    (zero : U.weight.mean = 0) (named : U.label = sampledPrimaryLabel)
    (palettes : ∀ x : M, ∃ P : Finset Letter,
      (P.card:ℝ) ≤ cover.countRate*L.amplitude^(-(cover.loss:ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ P)
    (o : idx → CriticalEmbedding.E n) (mesh : Pos) (index : Cut → Fin n → ℤ)
    (distinct : Injective (fun c ↦ (G.origin c,index c)))
    (m : ℕ) (register K : ℝ≥0)
    (many : cover.countRate ≤ register) (reserve : (cover.loss:ℝ) ≤ 1/640)
    (tiny : L.amplitude ≤ (rawPairLimit (expandedCellCount n (Fintype.card idx)) register
      (rawPairTransfer (L.transition m) m*K):ℝ))
    (data : QuarticComponentData n idx G.count) (keep : Fin G.count → Prop) [DecidablePred keep]
    (fees : ∀ a, keep a → G.expandedPacketPrice o mesh index m K data a) :
    quarticModeBill L (0:Fin 3).succ m data keep := by
  classical
  apply quarticModeBill_of_active_prices
  intro b z hz
  let active := fun a ↦ data.packetValue b z a ≠ 0 ∨ ∃ k ≤ m, data.packetError b z k a ≠ 0
  let A := Finset.univ.filter fun a ↦ keep a ∧ active a
  have mem (a) : a ∈ A ↔ keep a ∧ active a := by
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  let unit := rawPairTransfer (L.transition m) m*K
  let move := (unit:ℝ)*L.amplitude^(-(1/64:ℝ))/L.δ
  let error := (unit:ℝ)*L.amplitude^(73/64:ℝ)
  have pos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have power := L.positive
  have read (a) (ha : a ∈ A) :
      let c := mixedGridCell G.labels a
      (tsupport (G.partition c)).Nonempty ∧
      L.chart (G.origin c) ((L.chart b).symm z) ∈ closedBall
        (nativeGridCenter (o (G.origin c)) mesh (index c)) (materialGridRadius n mesh) ∧
      data.packetValue b z a ≤ move ∧ ∀ k ≤ m, data.packetError b z k a ≤ error := by
    obtain ⟨kept,live⟩ := (mem a).mp ha
    obtain ⟨d₀,speed,total,clock,wide,left,right,price,residual,seen⟩ := fees a kept
    subst d₀
    rcases seen b z hz with ⟨off,flat⟩ | ⟨present,ball,value,comparison⟩
    · rcases live with bad | ⟨k,hk,bad⟩
      · exact (bad off).elim
      · exact (bad (flat k hk)).elim
    have paid := rawPairTransfer_paid (L.transition m) m K pos wide left right price residual
    exact ⟨present,ball,value.trans_le paid.1,fun k hk ↦ (comparison k hk).trans_le (paid.2 k hk)⟩
  have size := G.expanded_quadratic_count cover zero named palettes o mesh index distinct A
    ((L.chart b).symm z) (fun a ha ↦ ⟨(read a ha).1,(read a ha).2.1⟩)
  let slots := ⌊(cover.countRate:ℝ)*L.amplitude^(-(cover.loss:ℝ))⌋₊
  have bound : (slots:ℝ) ≤ (register:ℝ)*L.amplitude^(-(cover.loss:ℝ)) :=
    (Nat.floor_le (mul_nonneg cover.countRate.2 (Real.rpow_nonneg power.le _))).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr many) (Real.rpow_nonneg power.le _))
  have total := rawPairLimit_fields power L.small pos
    (Real.rpow_le_one power.le L.small L.exponent_nonneg)
    (expandedCellCount n (Fintype.card idx)) register unit tiny reserve bound size
  refine ⟨A,A.card,(Real.sqrt L.amplitude)^2*move,(Real.sqrt L.amplitude)^2*error,
    fun a ha ↦ ((mem a).mp ha).1,le_rfl,?_,?_,?_,?_,?_,total.2⟩
  · intro a ha off
    exact ⟨Classical.byContradiction fun h ↦ off ((mem a).mpr ⟨ha,Or.inl h⟩),
      fun k hk ↦ Classical.byContradiction fun h ↦ off ((mem a).mpr ⟨ha,Or.inr ⟨k,hk,h⟩⟩)⟩
  · intro a ha
    exact ⟨mul_le_mul_of_nonneg_left (read a ha).2.2.1 (sq_nonneg _),
      fun k hk ↦ mul_le_mul_of_nonneg_left ((read a ha).2.2.2 k hk) (sq_nonneg _)⟩
  · unfold move
    positivity
  · unfold error
    positivity
  · change (A.card:ℝ)*((Real.sqrt L.amplitude)^2*move) ≤
      L.amplitude^((((1:ℕ):ℝ)+1)/2-1/40)*L.δ^(-3*((1:ℕ):ℝ)/2)
    rw [Nat.cast_one,mul_one,show ((1:ℝ)+1)/2 = 1 by norm_num]
    exact total.1

#print axioms expandedPacketPrice
#print axioms expanded_quadratic_bill
end RegisteredGridSpectrum
end CriticalEmbedding.Convergence
end
