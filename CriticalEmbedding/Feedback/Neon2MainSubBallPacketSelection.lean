import CriticalEmbedding.Feedback.RadialSamplingPrice

/-! Pull back the actual elected sub-ball nodes and the unused-room defaults.
The statement has no book, normal chart, manifold, slot inverse or carrier
parameters. All packets use the original positive Haar strata and the same
elected affine sub-ball data. In an occupied room, its default can be one of
its already elected packets; a room with no sites uses positivity of the
unchanged strata instead. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped Classical NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainSubBallPacketSelection

open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The labeled packet at every actual site uses its given node; its
positive-stratum fallback does not require an additional election. -/
theorem radialSubBall_select_packets
    {Room : Type*} {Site : Room → Type*} {counts : Room → ℕ}
    (arity : ∀ i : Room, Fin (counts i) → ℕ)
    (degree slots : ℕ)
    (center : ∀ i : Room, radialMomentAmbient (arity i))
    (radius : ℝ)
    (U : ∀ i : Room, Fin slots → Set (radialMomentBody (arity i)))
    (hMass : ∀ i s, (0 : ℝ≥0∞) < radialMomentHaar (arity i) (U i s))
    (pull : ∀ i : Room, ∀ node : Fin slots → radialMomentBody (arity i),
      (∀ s, node s ∈ U i s) →
      ∃ pack : RadialFixedMomentPacket (arity i) degree slots,
        ∀ s, (node s).val = center i + radius • (pack.rule.node s).val)
    (nodes : ∀ v : (Σ i : Room, Site i), Fin slots → radialMomentBody (arity v.1))
    (hNode : ∀ v s, nodes v s ∈ U v.1 s) :
    ∃ (pack : ∀ v : (Σ i : Room, Site i), RadialFixedMomentPacket (arity v.1) degree slots)
      (pack_default : ∀ i : Room, RadialFixedMomentPacket (arity i) degree slots),
      (∀ v s, (nodes v s).val = center v.1 + radius • ((pack v).rule.node s).val) ∧
      (∀ i : Room, Nonempty (Site i) →
        ∃ v : Site i, pack_default i = pack ⟨i, v⟩) := by
  classical
  have hp (v : Σ i : Room, Site i) := pull v.1 (nodes v) (hNode v)
  choose pack hPack using hp
  have hDefault (i : Room) : Nonempty (RadialFixedMomentPacket (arity i) degree slots) := by
    have hu (s : Fin slots) : (U i s).Nonempty := by
      by_contra hempty
      have heq : U i s = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      have hm := hMass i s
      rw [heq, measure_empty] at hm
      exact lt_irrefl 0 hm
    choose pt hpt using hu
    obtain ⟨p, _⟩ := pull i pt hpt
    exact ⟨p⟩
  let fallback (i : Room) := Classical.choice (hDefault i)
  let pack_default (i : Room) :=
    if h : Nonempty (Site i) then pack ⟨i, Classical.choice h⟩ else fallback i
  refine ⟨pack, pack_default, hPack, ?_⟩
  intro i hi
  refine ⟨Classical.choice hi, ?_⟩
  simp only [pack_default, dif_pos hi]

end CriticalEmbedding.Feedback.Neon2MainSubBallPacketSelection
