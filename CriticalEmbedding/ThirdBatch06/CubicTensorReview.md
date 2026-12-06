# Cubic tensor witness: phase-one review

The two definitions and two theorem headers in CubicTensorBlueprint.md have SHA256 `53e22bedee9fb7b546e7e4067698afe84c24699d3bf8d79b542d1f116e081393`. The root and the same proof, reuse and independent-review roles read the complete proposal before production implementation. The additional scope is Issue #1 comment 7461156349.

## Same data and conventions

For row indices a,c and right index ν, the actual column entry is `m j * q j (A a) * e j ν (F (A c))`. Both factors come from the same A and F. The labelwise weight is formed from the same e,m and witness Λ. The first identity unfolds the existing frozenWeightedWitness at that actual frozen row table. It uses a commutative field, ordinary transpose and Function.uncurry in the displayed row order.

Here q is the raw, unmasked square reading. The mask appears once in each column and once in each corresponding witness weight. The earlier FrozenWitness blueprint also described a valid specialization with the mask placed in q. That is an alternative specialization of the same general definition; its mask must not also be included in the CubicTensor weight. Zero masks require no exception to the new identity.

For a complex field the pairing is bilinear: conjugating the column matrix would change it. Mathlib Matrix.vec orders its coordinates differently, so the proof must retain Function.uncurry Λ. The planned complex and two-row examples distinguish these errors.

## Reuse and scope

The kernel dimension concerns `C.transpose.mulVecLin` for the very C in the first identity. Matrix.rank_transpose and finite-domain rank–nullity give the exact dimension. Existing column-space and kernel criteria supply the full-span equivalence; there is no new abstract rank criterion. The first identity requires finite rows and right indices, while the dimension/rank conclusion also requires finite labels. Neither S nor Y is required to be finite-dimensional. Empty index types and zero masks remain in the statement.

The original SignedPencils P01.04.a/b/c blueprint keeps pair selection, surjectivity of actual frozen observations, the V0 bound, surviving-label selection, zero-weight counts and multi-point/projective incidence charges with its original owner. P04 keeps the geometric common-variation producers. The current tree, complete 650-comment ledger and selected original interfaces did not contain this separate exact coordinate adaptation. The source is the fixed 60a95780 manuscript, TeX blob c823daa5, lines 1605–1615.

Status at this publication: reviewed signatures and dependency graph only. No CubicTensor production Lean source, elaboration, successful native theorem check or axiom query is included. Implementation begins after immutable full-text readback of this blueprint.

## Anonymous composition check

CubicTensorConsumerPlan.md fixes one additional anonymous check in CubicTensorChecks.lean, with no new public name or producer premise. Its exact head, SHA256 c579ae3689b4e622e7f108c38c6992629ff152307808d919b7e32ee02bfb1a6c, was independently read by the root and the original three roles. It combines the actual selected-label weight test, weightedReadings rank, frozen joint fiber and dimension, and cubic-matrix identity for the same inputs. It compares witness values at B and A; it does not force the base value to be zero. The original four production headers are unchanged. This check is also specified before its implementation.
