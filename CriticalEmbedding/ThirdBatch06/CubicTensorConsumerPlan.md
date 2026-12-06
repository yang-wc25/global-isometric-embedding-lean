# Proposed anonymous integration check for the same marked cubic matrix

This is a signature proposal. It introduces no production declaration or additional mathematical assumption for the manuscript. The row-freeze, unmasked score, observation family, mask, left base table, and witness matrix are shared by every occurrence below. The second level condition compares the two full cubic matrices recomputed at B and at A with the very same witness Λ.

```lean
open scoped BigOperators
open CriticalEmbedding.ThirdBatch06

example {K S Y ρ ν J ι : Type*} [Field K]
    [AddCommGroup S] [Module K S] [FiniteDimensional K S]
    [AddCommGroup Y] [Module K Y]
    [Fintype ρ] [Fintype ν] [Fintype J] [Fintype ι]
    (F : S →ₗ[K] Y) (q : J → Module.Dual K S)
    (e : J → ν → Module.Dual K Y) (m : J → K) (A : ρ → S)
    (Λ : Matrix ρ (ρ × ν) K) (sel : ι ↪ J)
    (hq : LinearIndependent K (fun i => (q (sel i)).comp F.ker.subtype))
    (hm : ∀ i, m (sel i) ≠ 0)
    (hrow : ∀ i, ∃ a : ρ,
      (∑ k : ρ × ν, Λ a k * e (sel i) k.2 (F (A k.1))) ≠ 0) :
    let D := frozenWitnessDirection F q (cubicWitnessWeights e m Λ) A
    {B : ρ → S |
      F.compLeft ρ B = F.compLeft ρ A ∧
      (cubicOuterColumns F q e m B).transpose.mulVec (Function.uncurry Λ) =
        (cubicOuterColumns F q e m A).transpose.mulVec (Function.uncurry Λ)} =
      (fun h : ρ → S => A + h) '' (D : Set (ρ → S)) ∧
    Module.finrank K D + Fintype.card ρ * Module.finrank K F.range + Fintype.card ι ≤
      Fintype.card ρ * Module.finrank K S
```

For each selected label j=sel(i), insert a single coordinate vector at the row a supplied by hrow. Its evaluation by the actual frozen dual weight is the product of m(j) and the displayed nonzero scalar sum. Thus the dual weight is nonzero even when its successful row changes with i. The classical decidable equality needed to form this test vector can be local to the proof. The score q remains unmasked, and the independent family is its actual restriction to ker F.

Apply `weightedReadings_rank_fibers` to these very restricted scores, base weights and selected labels. Its first conjunct bounds the rank of the same T in `frozenWitnessJointFiber_finrank`; substitution gives the displayed inequality. Use `frozenWitnessJointFiber` for the exact joint level, and `cubicWitness_eq_transpose_mulVec` twice, once at a variable B and once at A. The equality of matrices evaluated on Λ is one of the level conditions even when its value at A is nonzero. Forcing the witness value to zero would require another hypothesis.

No dimension condition on Y, two distinct nonzero witnesses, common successful row, regularity of the weights, or globally linear dependence on B is used. The label set may be empty. For nonempty selected labels and an empty left or right index, hrow is contradictory, as it should be. On a row-frame chart one subsequently intersects the translated joint level with the chart domain. Costs for varying Λ, releasing the frozen readings, or adding chart constraints require the original geometric arguments.
