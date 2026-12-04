import CriticalEmbedding.Coefficients.Continuation.AllMaskedListFloors

/-! Produce an actual common small-coupling interval for the masked kernel
bounds in manuscript 1436–1471, using the same complete compact mark.
This uses the already proved Stress kernel persistence, not image compactness. -/

namespace CriticalEmbedding.Coefficients.Continuation

open Set Filter
open scoped Topology BigOperators Classical

/-- Baseline detection and the simultaneous mask-loss budget produce one
positive floor and one closed coupling interval for all fixed lists. The
held operator, masks and rows must be the actual jointly continuous families.
Their kernel ranks are allowed to vary. -/
theorem coupledMaskedListFloors {P E F I : Type*}
    [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I] [DecidableEq I]
    (U : Set ℝ) (hU : U ∈ 𝓝 (0 : ℝ))
    (B : ℝ × P → E →L[ℝ] F) (row : ℝ × P → I → E →L[ℝ] ℝ)
    (mask : ℝ × P → I → ℝ)
    (hB : ContinuousOn B (U ×ˢ (univ : Set P)))
    (hrow : ∀ i, ContinuousOn (fun z => row z i) (U ×ˢ (univ : Set P)))
    (hmask : ∀ i, ContinuousOn (fun z => mask z i) (U ×ˢ (univ : Set P)))
    (k d m : ℕ) (hbudget : k + d ≤ m)
    (hloss : ∀ x : P, (Finset.univ.filter fun i => mask (0, x) i = 0).card ≤ d)
    (hdetect : ∀ x : P, ∀ v : E, B (0, x) v = 0 → v ≠ 0 →
      ∀ t : Finset I, t.card = k → ∃ i ∈ t, row (0, x) i v ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| ≤ δ →
      ε ∈ U ∧ ∀ s : Finset I, s.card = m → ∀ x : P, ∀ v : E,
        B (ε, x) v = 0 → κ * ‖v‖ ^ 2 ≤
          ∑ i ∈ s, (mask (ε, x) i * row (ε, x) i v) ^ 2 := by
  have hzero : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have hbase : Continuous (fun x : P => ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
  have hin (x : P) : ((0 : ℝ), x) ∈ U ×ˢ (univ : Set P) := ⟨hzero, mem_univ x⟩
  have hB₀ : ContinuousOn (fun x : P => B (0, x)) univ :=
    (hB.comp_continuous hbase hin).continuousOn
  have hr₀ (i : I) : ContinuousOn (fun x : P => row (0, x) i) univ :=
    ((hrow i).comp_continuous hbase hin).continuousOn
  have hm₀ (i : I) : ContinuousOn (fun x : P => mask (0, x) i) univ :=
    ((hmask i).comp_continuous hbase hin).continuousOn
  obtain ⟨κ, hκ, hfloor⟩ := compactAllMaskedListFloors univ isCompact_univ
    (fun x => B (0, x)) (fun x => row (0, x)) (fun x => mask (0, x))
    hB₀ hr₀ hm₀ k d m hbudget (fun x _ => hloss x) (fun x _ => hdetect x)
  let weighted (z : ℝ × P) (i : I) : E →L[ℝ] ℝ := mask z i • row z i
  have hw (i : I) : ContinuousOn (fun z => weighted z i) (U ×ˢ (univ : Set P)) :=
    (hmask i).smul (hrow i)
  obtain ⟨δ, hδ, hpersist⟩ := CriticalEmbedding.Stress.exists_named_row_floor_interval_of_continuousOn
    U hU B weighted hB hw m κ hκ (fun s hs x v hv => by
      simpa only [weighted, smul_apply, smul_eq_mul] using hfloor s hs x (mem_univ x) v hv)
  refine ⟨κ / 2, half_pos hκ, δ / 2, half_pos hδ, ?_⟩
  intro ε hε
  obtain ⟨heU, he⟩ := hpersist ε (hε.trans_lt (half_lt_self hδ))
  refine ⟨heU, ?_⟩
  intro s hs x v hv
  simpa only [weighted, smul_apply, smul_eq_mul] using he s hs x v hv

#print axioms coupledMaskedListFloors

end CriticalEmbedding.Coefficients.Continuation
