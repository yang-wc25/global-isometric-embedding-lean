# R6.F proof and source review

The compiled anonymous example in `AnalyticPivotFamilyChecks.lean` pulls the R6 chart back along the given matrix family `A` and adds zero public declarations. The parameter space `P` is an arbitrary real normed vector space. The two matrix index types are finite. The only regularity input on `A` is real `ContDiffOn ℝ ∞ A O` for the given open set `O`. The result applies to infinite-dimensional and incomplete parameter spaces and to constant matrix families. It requires neither injectivity nor a submersion hypothesis on `A`.

The proof uses one R6 chart. Its pullback keeps the original parameter `p` in both directions. Both chart domains require `p ∈ O` and a nonzero determinant for the same chosen minor of `A p`. The forward map is smooth on `O ×ˢ univ`, the inverse on the target. The form coordinates are the fixed kernel coordinate and the ordinary-transpose compression of the original form. For every natural threshold `k`, the chart carries the actual restriction-rank-at-most-`k` locus on `rank (A p) = r` exactly onto the corresponding locus of the compressed form. In the reverse inclusion, the first coordinate of the original chart identifies its witness matrix with `A p`. Pairing its witness form with that very `p` gives the preimage.

For `r = 0` the empty pivot has determinant one, the compressed block is empty, and the fixed kernel coordinate recovers the original form. The rank-locus assertion still tests `rank (A p) = 0`. For empty `O` both chart domains are empty, while the stated global forward coordinate formula still applies.

## Source identity and native evidence

The final 6646-byte source starts with all 1863 bytes of the published header, including its final LF. Its SHA-256 is `a32438df07b08ea81f73ec2aed716782886baf5b3115c51083c365be8ad252e0`. The sole proof change explicitly types the source of the final second projection as `Matrix M N ℂ × Z × T`. Independent byte comparison with the private query confirmed the same 1641-byte binders and conclusion, and the same 4783-byte body. Reversing the private declaration rename and removing the query trailer recovers the canonical source byte for byte.

| Native record | Result |
| --- | --- |
| Original lease 01, session 77845 | Final outcome unknown after transport loss. The last preserved ticket lists zero commands. |
| Recovery lease 02, build 01 | Exit 1 on the 6605-byte candidate. Line 143 inferred the pulled-back parameter space as the source of the projection. |
| Recovery lease 02, build 02 | Exit 0 in 7.483884571 s, 2566 jobs. All 25 tracked inputs matched at start and finish. |
| Recovery lease 02, query 01 | Exit 0 in 8.285472489 s. The 4698-byte output contains the complete type and the axiom list `propext`, `Classical.choice`, `Quot.sound`. All 26 tracked inputs matched. |

Recovery session 40923 released its lock explicitly. R6.F verifies the smooth family chart and its rank-set identity. Algebraic and real-locus dimension bounds and the common election on the actual raw parameters remain obligations of the original geometric proof. Theorem 1 remains open.
