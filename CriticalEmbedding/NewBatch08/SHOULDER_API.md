# W5 support-local quantitative interface

`GuardedSqrtLocalJets.lean` exports `CriticalEmbedding.NewBatch08.guardedSqrt_scaled_jets_of_localQ`.

First fix a finite order `j : ℕ`, a positive corrected-coefficient floor `c`, and three real budgets `Z A B` with `0 ≤ Z`. The theorem chooses one nonnegative output constant before the model space, domains, functions, observation set or scale.

The quantified inputs, in order, are the following.

1. A real normed model space D, open sets O and U, and a pricing set S. The declaration takes `(O U S : Set D) (hO : IsOpen O) (hU : IsOpen U) (hSO : S ⊆ O)`.
2. The guard and the two original data `(ζ Q e : D → ℝ)`. The broad patch contains the part of the closed guard support in O, expressed by `O ∩ tsupport ζ ⊆ U`. The guard is smooth on O. The input coefficient Q and the signed correction e are smooth on `O ∩ U`. Their values elsewhere can be chosen freely subject to the plateau condition on e.
3. On O the guard is nonnegative. At each point of O where e is nonzero the guard equals one. These hypotheses hold on the open observation domain so the product identity holds as an equality of germs.
4. A positive scale `ell`. On `S ∩ tsupport ζ` the corrected coefficient has floor `c ≤ Q x + e x`. On this same set the actual derivatives of ζ, Q and e through order j have respective ceilings Z, A and B after multiplication by `ell^i`.

For every `k ≤ j` and every `x ∈ S`, the result bounds `ell^k * ‖iteratedFDeriv ℝ k (fun y ↦ Real.sqrt (guardedIntensity ζ Q e y)) x‖` by the chosen constant. On the closed support, apply `guardedSqrt_scaled_jets` on the open intersection. At all other priced points, the actual square root vanishes on a neighborhood. The qualitative regularity of the canonical root at the shoulder and the finite correction tail have their own declarations. [Previously frozen W5 plan](SHOULDER_PLAN.md)
