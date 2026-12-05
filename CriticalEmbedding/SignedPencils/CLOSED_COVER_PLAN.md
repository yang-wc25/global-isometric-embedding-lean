# Actual K classes and the closed-cover product

Original #6; fixed manuscript `60a95780`, TeX1873–1899. These local edges
remain under `SignedPencils/`, with the public DAG unfrozen.

1. `ProjectorGroupCompletion` and `ProjectorRestriction` produce equality
   and restriction in the group completion of actual finite projection
   bundle isomorphism classes. `ClosedClassExtension` consumes that equality
   on a true closed subset and produces actual global stabilized arrows.
   Their mutual inverse equations hold on that subset, not everywhere.
2. The already checked `ProjectorMapExtension` uses actual rectangular
   finite-dimensional Tietze extension and compresses by the original
   projectors. Thus genuine closed refinements suffice. No CW subcomplex
   or triangulation has been produced by the closed-refinement theorem.
3. The actual finite tensor complex must be constructed from these same
   arrows, with its graded signs and square-zero differential. Each point
   of the cover must yield a contraction from a genuinely invertible
   factor. An inverse equation is not inserted as an endpoint assumption.
4. A candidate simplification of the last splitting step is to combine
   local continuous contractions by a finite partition of unity and
   normalize the resulting actual contraction by `h ↦ h d h`. The planned
   `P02/NormalizedContraction.lean` proves the noncommutative identities:
   if `d*d=0`, `d*h+h*d=p`, `d*p=d`, and `p*h=h`, then
   `(h*d*h)^2=0`, `d*(h*d*h)+(h*d*h)*d=p`, and
   `(d+h*d*h)^2=p`. For supported odd operators this will give a genuine
   isomorphism between the two parity projection bundles. The actual
   contraction and parity operator must still be produced; these ring
   identities alone do not prove the closed-cover product vanishes.
5. The geometric tensor/direct-sum semiring and the same K ring are the
   definitions agent's producers. The actual exterior-power Whitney
   identity is the proofs agent's producer. The closed-cover complex and
   its continuous contraction remain root-side work, without duplication
   of B03/B04's separate Hardy/Koszul Hilbert-space construction.

The bounded Mathlib homology search found categorical contractibility
theorems but no directly applicable normalization for the actual supported
continuous ambient operators used here. Existing generic algebra and
finite partition-of-unity APIs are reused. Any changed proof route is
reported as an explicit local derivation; it does not add a new assumption
to the original high-corank theorem or Theorem 1.
