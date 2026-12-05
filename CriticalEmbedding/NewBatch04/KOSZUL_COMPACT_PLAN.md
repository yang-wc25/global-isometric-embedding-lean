# K6b: compact square error from the published tensor compactness producer

This one-theorem graph is fixed before implementation. Root owns only
`CriticalEmbedding/NewBatch04/KoszulCompact.lean` and its check source.
The exact square identity is the same two-theorem K6a module; the finite
tensor compactness source is B03's unique TensorCompact.lean at immutable
commit 221eb7596850b2416b6cf672b6581335b1846b23, Git blob
5e4f8ba97ba1a73b2a246783726a80b1dd09dafa. The latest synchronized main is
120685f9871f2ea2749b47fc8d7c8286dee0f8dc. B03's public release registration
7443735093 explicitly invites consumption of CP16 and genuine degree
projections; neither producer is reimplemented here.

The sole public theorem is

```lean
isCompactOperator_hilbertKoszulDirac_square_sub_id
    {m : ℕ} (hm : 0 < m) :
  IsCompactOperator ((hilbertKoszulDirac m).comp (hilbertKoszulDirac m) -
    ContinuousLinearMap.id ℂ (HardyKoszulSpace m))
```

Rewrite by K6a's actual negative finite-sum identity. For each `i,j`,
the already published `isCompactOperator_hardyCommutator j i` supplies
compactness of its actual left factor. Apply B03's
`isCompactOperator_mapL_euclidean ℂ (HardySpace m) (Finset (Fin m))`
with the exact bounded exterior factor `C_i.comp W_j`. Finite sums and
negation preserve compactness. The theorem adds no compactness hypothesis,
normality, chosen surrogate operator or finite-dimensionality of HardySpace.

This node is excluded from the fourth packet. Fredholm parity/index and
the concrete harmonic-kernel calculation remain separate. The generic
square-zero Hilbert energy/kernel leaves stay with B03 CP20. At `m=0`
the identity-subtracted K6a formula is not invoked; this theorem explicitly
requires `m>0`. No global theorem or counterexample is claimed.
