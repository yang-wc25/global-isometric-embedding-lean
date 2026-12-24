import CriticalEmbedding.SignedPencils.P04.CompactNativeJetSampling

open CriticalEmbedding.SignedPencils.P04

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- Take a single positive minimum only after fixing each first index's witnesses.
The predicate may quantify over all allowed changes of chart. -/
theorem uniformPositivePairFloor {I : Type*} [Fintype I]
    {P : I → I → ℝ → Prop}
    (pay : ∀ i j, ∃ c : ℝ, 0 < c ∧ P i j c)
    (down : ∀ i j c b, P i j c → b ≤ c → P i j b) :
    ∃ c : ℝ, 0 < c ∧ ∀ i j, P i j c := by
  classical
  let fee (a : I × I) : ℝ := (pay a.1 a.2).choose
  have pos (a : I × I) : 0 < fee a := (pay a.1 a.2).choose_spec.1
  obtain ⟨c, hc, le⟩ := positive_floor_on_finset fee pos Finset.univ
  refine ⟨c, hc, ?_⟩
  intro i j
  exact down i j (fee (i, j)) c (pay i j).choose_spec.2 (le (i, j) (Finset.mem_univ _))

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
