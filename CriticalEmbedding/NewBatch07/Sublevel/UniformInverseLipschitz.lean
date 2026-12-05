import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A common Lipschitz bound on the images of a compact family

The joint inverse is differentiated at the points `(p, f (p, x))` traced
by the compact parameter and source sets. Its Lipschitz constant on this
compact image applies to each fixed-parameter slice.
-/

namespace CriticalEmbedding.NewBatch07.Sublevel

open Set
open scoped NNReal

/-- Joint inverse germs on the actual compact family of images supply a
single Lipschitz bound for every parameter in the guard. -/
theorem exists_uniform_inverse_lipschitz_on_compact_images
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (f : P × E → F) (hf : ContinuousOn f (Q ×ˢ K))
    (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, f (p, x))) :
    ∃ L : ℝ≥0, ∀ p ∈ Q,
      LipschitzOnWith L (fun y => G (p, y)) ((fun x => f (p, x)) '' K) := by
  let T := (fun z : P × E => (z.1, f z)) '' (Q ×ˢ K)
  have hT : IsCompact T :=
    (hQ.prod hK).image_of_continuousOn (continuousOn_fst.prodMk hf)
  have hlocal : LocallyLipschitzOn T G := by
    rintro _ ⟨⟨p, x⟩, hx, rfl⟩
    obtain ⟨L, t, ht, hLip⟩ := (hG p hx.1 x hx.2).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩
  obtain ⟨L, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hT hlocal
  refine ⟨L, ?_⟩
  intro p hp
  have hmaps : MapsTo (Prod.mk p) ((fun x => f (p, x)) '' K) T := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(p, x), ⟨hp, hx⟩, rfl⟩
  intro y hy z hz
  simpa [Prod.edist_eq] using hLip (hmaps hy) (hmaps hz)

end CriticalEmbedding.NewBatch07.Sublevel
