# A chord paired with the derivative at its second endpoint

Round 1 verified `CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity`. Let $f:E\to F$ be $C^1$ at $a$, with $Df(a)$ injective. The source is a finite-dimensional real normed space and the target is a real inner product space. There are a single $c>0$ and a neighborhood $U$ of $a$ such that every $x,y\in U$ satisfy

$$
c\|x-y\|^2\leq \langle f(x)-f(y),Df(y)(x-y)\rangle .
$$

The right side uses the derivative at the actual second endpoint. The six-line native type has five instance binders. It imposes finite dimensionality only on $E$ and applies to incomplete targets. [Producer](LocalImmersionCoercivity.lean) · [Native type and axioms](verification/local-immersion-coercivity-2026-12-05/round-1/LocalImmersionCoercivityChecks-strict.log)

## Estimate and normal chords

Write $A=Df(a)$. Injectivity on the finite-dimensional source gives $m>0$ with $m\|h\|\leq\|Ah\|$. Set $\delta=m/4$. Strict differentiability of $f$ controls its deviation from $A$ for every pair in one neighborhood. Continuity of $Df$ at $a$ controls $Df(y)-A$ in operator norm on another neighborhood. Take their intersection before choosing either endpoint. Set $h=x-y$, $q=f(x)-f(y)$ and $t=Df(y)h$. The resulting inequalities are

$$
\|q-t\|\leq2\delta\|h\|,\qquad
\|t\|\geq3\delta\|h\|.
$$

The Cauchy–Schwarz inequality applied to $t-q$ and $t$ gives $\langle q,t\rangle\geq\|t\|(\|t\|-2\delta\|h\|)\geq3\delta^2\|h\|^2$. Thus $c=3\delta^2$ works for the whole neighborhood, including coincident endpoints and a zero-dimensional source. The anonymous consumer takes the same $U$. If the chord belongs to the orthogonal complement of the range of $Df(y)$, its inner product with $t$ vanishes. Positivity of $c$ forces $x=y$. [Registered estimate](LocalImmersionCoercivityPlan.md) · [Checked consumer](LocalImmersionCoercivityChecks.lean)

## Run evidence

| Gate | Exit | Elapsed seconds | Output |
| --- | ---: | ---: | --- |
| Lake build of six prerequisite entries | 0 | 4.739256 | 2496 jobs, zero warnings |
| Strict producer elaboration | 0 | 8.365274 | One axiom report, zero warnings |
| Strict observer elaboration | 0 | 7.836721 | One type, one axiom report and one anonymous example, zero warnings |
| Lake build of the observer and public root | 0 | 13.732185 | 2623 jobs, eight module-import warnings |

The final Lake gate emitted one warning while building the **new observer** because its ordinary import of `Mathlib.Analysis.InnerProductSpace.Orthogonal` crosses into a module-system library. The other seven warnings were replayed, five from `GlobalEmbedding.Paper.InducedMetric` and two from `CriticalEmbedding.Foundations.Target`. Both direct strict commands used `-j 1 -DwarningAsError=true`. The producer and observer each printed exactly `propext`, `Classical.choice` and `Quot.sound` for the same name. Lake used the existing shared cache. The run acquired the lock at 23:57:42.326845 UTC and finalized at 23:58:17.024611 UTC on 5 December 2026. This was its first compiler attempt. [Four commands and exits](verification/local-immersion-coercivity-2026-12-05/round-1/receipt.json) · [Producer output](verification/local-immersion-coercivity-2026-12-05/round-1/LocalImmersionCoercivity-strict.log) · [Final Lake warnings](verification/local-immersion-coercivity-2026-12-05/round-1/lake-build.log)

The independent audit recomputed all seven source and control hashes, three verifier and plan hashes, and eight pinned Mathlib entry hashes. The two candidate snapshots and the runner snapshot match their working files byte for byte. The five previously published source and control files match their complete remote blobs from registration commit `72434fcd59c7bdb2bf80658d04a458e937236d13`. Both Lean headers match the 10790-byte pre-registration plan prefix verbatim. The verified producer has Git blob `65f72476ddbd37e08817ea56ee6c7a6e7000b873`. [Machine-readable audit](verification/local-immersion-coercivity-audit.json)

At this checkpoint 96 B10 names are published and covered by the T16 joint validation. Publishing T17 would give 97 public names, comprising 80 theorems, including four named checks, and 17 definitions. T17 validates one new theorem and its anonymous consumer. The earlier joint scope stays at 96. Original Reference retains the passage through manifold charts, assembly along the diagonal, uniform push-off and intersection arguments. The prescribed-metric Theorem 1 remains open.
