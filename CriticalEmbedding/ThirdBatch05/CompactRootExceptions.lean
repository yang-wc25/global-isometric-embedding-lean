module

public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Compact-mark root exceptions

The root relation and the singular-root relation remain explicit.  The theorem
is a topological input to `BadCover`, not a construction of the geometric
incidence or a proof of the rank-stratum dimension estimates.
-/

public section

namespace CriticalEmbedding.ThirdBatch05

open Set Filter Topology

/-- On a compact mark space, roots with local uniqueness in a common parameter
rectangle cannot coalesce outside the closed singular relation.  The parameter
set having a singular point or two distinct roots is therefore closed.

No separation, countability, or nonemptiness assumptions are needed. -/
theorem isClosed_root_exception_parameters
    {P K : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
    {R S : Set (P × K)} (hR : IsClosed R) (hS : IsClosed S)
    (hlocal : ∀ p z, (p, z) ∈ R → (p, z) ∉ S →
      ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
        ∃ V : Set K, IsOpen V ∧ z ∈ V ∧
          ∀ q ∈ U, ∀ a ∈ V, ∀ b ∈ V,
            (q, a) ∈ R → (q, b) ∈ R → a = b) :
    IsClosed {p : P | (∃ z, (p, z) ∈ S) ∨
      ∃ a b, a ≠ b ∧ (p, a) ∈ R ∧ (p, b) ∈ R} := by
  classical
  have hSproj : IsClosed (Prod.fst '' S) := isClosedMap_fst_of_compactSpace S hS
  have hRproj : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace R hR
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change ¬ ((∃ z, (p, z) ∈ S) ∨
    ∃ a b, a ≠ b ∧ (p, a) ∈ R ∧ (p, b) ∈ R) at hp
  have hpS : p ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨q, z⟩, hz, hq⟩
    change q = p at hq
    subst q
    exact hp (Or.inl ⟨z, hz⟩)
  by_cases hroot : ∃ z, (p, z) ∈ R
  · obtain ⟨z, hz⟩ := hroot
    have hzS : (p, z) ∉ S := fun h => hp (Or.inl ⟨z, h⟩)
    obtain ⟨U, hU, hpU, V, hV, hzV, huniq⟩ := hlocal p z hz hzS
    let O : Set (P × K) := R ∩ Prod.snd ⁻¹' Vᶜ
    have hO : IsClosed O := hR.inter (hV.isClosed_compl.preimage continuous_snd)
    have hOproj : IsClosed (Prod.fst '' O) := isClosedMap_fst_of_compactSpace O hO
    have hpO : p ∈ (Prod.fst '' O)ᶜ := by
      rintro ⟨⟨q, w⟩, hw, hq⟩
      change q = p at hq
      subst q
      have hwR : (p, w) ∈ R := hw.1
      have hwV : w ∉ V := hw.2
      have hwz : w = z := by
        by_contra hne
        exact hp (Or.inr ⟨w, z, hne, hwR, hz⟩)
      exact hwV (hwz.symm ▸ hzV)
    have hN : (U ∩ (Prod.fst '' O)ᶜ) ∩ (Prod.fst '' S)ᶜ ∈ 𝓝 p :=
      ((hU.inter hOproj.isOpen_compl).inter hSproj.isOpen_compl).mem_nhds
        ⟨⟨hpU, hpO⟩, hpS⟩
    apply mem_of_superset hN
    intro q hq
    rintro (⟨w, hw⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact hq.2 ⟨(q, w), hw, rfl⟩
    · have haV : a ∈ V := by
        by_contra hn
        exact hq.1.2 ⟨(q, a), ⟨ha, hn⟩, rfl⟩
      have hbV : b ∈ V := by
        by_contra hn
        exact hq.1.2 ⟨(q, b), ⟨hb, hn⟩, rfl⟩
      exact hab (huniq q hq.1.1 a haV b hbV ha hb)
  · have hpR : p ∈ (Prod.fst '' R)ᶜ := by
      rintro ⟨⟨q, z⟩, hz, hq⟩
      change q = p at hq
      subst q
      exact hroot ⟨z, hz⟩
    have hN : (Prod.fst '' R)ᶜ ∩ (Prod.fst '' S)ᶜ ∈ 𝓝 p :=
      (hRproj.isOpen_compl.inter hSproj.isOpen_compl).mem_nhds ⟨hpR, hpS⟩
    apply mem_of_superset hN
    intro q hq
    rintro (⟨z, hz⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact hq.2 ⟨(q, z), hz, rfl⟩
    · exact hq.1 ⟨(q, a), ha, rfl⟩

end CriticalEmbedding.ThirdBatch05
