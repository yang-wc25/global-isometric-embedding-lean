# AH40: a bounded physical reading on the second ordinary host

## Frozen phase-one contract

Claim [Issue 1 / 7458518432](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7458518432) reserves this directory for B01. The baseline is `b304a112525dc2d1864477d9b21f3902f4d808f7`, tree `55d7baabf249b57957bc6fdd5c83ba18e0a8a427`. The registered public name is `CriticalEmbedding.NewBatch01.second_host_sublevel_of_bounded_directional_witness`. The integration check is one anonymous application of the published AH38 producer.

**This packet freezes the DAG, reuse inputs and complete declaration texts. It contains zero canonical Lean sources, zero proof bodies and zero AH40 native results.** The two `.lean.txt` files are declaration documentation. They are not imports or elaborated theorems. After this phase-one packet is published and read back, implementation may begin under the frozen contracts. Until the original executor returns, proof candidates remain explicitly uncompiled text.

The exact [producer header](Logs/ah40-phase1-01/SecondHost.header.lean.txt) is 1259 UTF-8 bytes, including one final LF, SHA256 `38d1331fbf1a1554403a4531fca26e9e515b4a3b5125ef7e4a908b69ac55b9ab`. The exact [anonymous consumer header](Logs/ah40-phase1-01/NativeConsumer.header.lean.txt) is 4724 bytes, SHA256 `b62fcff041da47ae52b4923bd3f9d70a8edbca505de385fd63088eeab6c1835f`. Both occur verbatim in the reviewed [proposal v2](Logs/ah40-phase1-01/proposal-v2.json). Attaching proofs must preserve these header bytes. Any needed change must be separately recorded and reviewed before treating an implementation as accepted.

The proposal's historical stage label remains `PHASE_ONE_PROPOSAL_ONLY`; the actual later registration is recorded separately. Its three review votes are static phase-one decisions, not compiler acceptance. The independent reviewer recovered the exact 4011-byte AH38 header by removing the added consumer conjunct, undoing its parentheses and restoring the original declaration name.

## Mathematical source and remaining owner obligations

The fixed paper is [critical-dimension-prescribed-metric.tex](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex), blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 2853–2874. Its mixed radial coefficient uses the second derivative of the **full** determinant, tested with the second ordinary direction. That direction remains independent of the first direction.

The intermediate bounded-reading estimate was already written by B03 in [SCHUR_JET_REUSE_HANDOFF.md](../../CompactParametrix/SCHUR_JET_REUSE_HANDOFF.md), blob `d9dba84279119d30ccd55710e54aa996f2f1257e`, lines 22 and 24. AH40 formalizes that existing argument. It does not claim a new mathematical discovery.

Original #6 / P05.02.a still has to produce the actual full determinant Hessian and its common physical reading bounds. Original #8 / Q02.04 and B07 / C11 still identify the highest bivariate radial coefficient, actual sampling law and measurable joint event. The pivot-Schur Hessian alone is not substituted for the full determinant Hessian. No equality of the two ordinary directions is assumed. The actual construction of those objects is not an input silently discharged by AH40.

## Exact quantitative contract

Fix the second coordinate equivalence
`e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V`.
Write `χ = homogeneousCoordinateEquiv E` and `L = χ ∘ e.symm`, as continuous linear maps. The coefficient norm of an original physical quadratic `Q` in these coordinates is
`λ = homogeneousCoefficientNorm (Q.comp e.toLinearMap)`.

The input already supplies an estimate for every unit-coefficient quadratic on the same readout `ν`, parameter set `T`, source set `K` and measure `μ`, with fixed positive `C, ε` and positive natural `N`. The new producer quantifies arbitrary positive real numbers `b, M` after those data. Define

```
m = b / (((1 + ‖L‖) * M) ^ 2)
s = (N : ℝ)⁻¹
```

For each `p ∈ T` and each original quadratic `Q`, assume merely
`∃ v, ‖v‖ ≤ M ∧ b ≤ |Q v|`.
The witness may depend on `p,Q`, need not lie on the host, and is never chosen as a continuous or measurable function. The conclusion asserts that `m`, `s`, `C * m ^ (-s)` and `m * ε` are positive and, for `0 < t < m * ε`, gives the same-measure estimate

```
μ {z ∈ K | |Q (ν (p,z))| ≤ t}
  ≤ ENNReal.ofReal ((C * m ^ (-s)) * t ^ s).
```

No normed or finite-dimensional structure on `D,Z` is required by the producer; `Z` only has its measurable-space structure. `V` is normed over the reals, without a separate finite-dimensional hypothesis. The supplied equivalence is the actual coordinate map. `E` is finite-dimensional because that is the existing coefficient-norm interface. No finiteness of `μ` or measurability of `K` is needed for the set inclusion and measure monotonicity. Empty `T` is allowed: positivity of `b,M` is explicit rather than inferred from existence of a test in a possibly empty family.

The coordinate equivalence is fixed. A varying family of frames would require a genuine common bound for its inverse-coordinate operator norm. AH40 does not manufacture such a bound.

## Fine dependency DAG

The machine-readable graph is [dag.json](dag.json). The leaves below are intended as private implementation lemmas; only AH40.4 is exported.

| Node | Dependencies | Independent proof obligation |
|---|---|---|
| AH40.1 | FiniteJet coefficient functional; fixed homogeneous coordinates; operator and finite-pi norm estimates | Evaluate the same original `Q v` as the coefficient functional on the outer product of `L v`, and bound its absolute value by `λ * ‖L v‖²`. |
| AH40.2 | AH40.1; `b,M > 0`; the actual witness | Bound `‖L v‖ ≤ (1 + ‖L‖) * M`; divide by its positive squared bound to obtain `0 < m ≤ λ`. |
| AH40.3 | AH40.2; published coefficient-norm scalar law; measure monotonicity | Normalize the same physical form by `λ⁻¹` and include its original sublevel set at `t` in the unit test at `t/m`, keeping `K,μ`. |
| AH40.4 | AH40.3; real-power division and negation | Apply the original unit bound at `t/m`, prove the stated positive constants and rewrite the result with the same `N`. |
| AH40.5 | AH40.4; AH38 exact published producer | Call AH38 once, retain every geometric and unit-estimate field, then append the estimate for every positive `b,M` on the same witnesses. |
| AH40.6 | AH40.4–5; original executor and fixed dependencies | Perform the genuine native, independent, Lake, public-type, axiom and publication gates. |

For AH40.1, put `q = (Q.comp e.toLinearMap).comp χ.symm.toLinearMap` and `u = L v`. Published `quadraticCoefficientFunctional_apply_outer` identifies `Q v` with the functional applied to `(i,j) ↦ u i * u j`. Each entry has norm at most `‖u‖²`, so the finite product norm has the same upper bound. Apply `ContinuousLinearMap.le_opNorm` first to the coefficient functional and then to `L`. This is an actual norm estimate on the original quadratic, not a change of the meaning of its coefficient norm.

For AH40.2, the positive denominator `A = (((1 + ‖L‖) * M)^2)` satisfies `b ≤ λ * A`. The fixed `m = b/A` is positive independently of `T`, including when `T` is empty. For each supplied witness, the displayed inequality gives `m ≤ λ`; hence that form has positive `λ` and may be normalized.

For AH40.3, take `Q̂ = λ⁻¹ • Q`. The published scalar law gives coefficient norm one. At a point in the original sublevel set, `|Q̂(ν(p,z))| = |Q(ν(p,z))|/λ ≤ t/m`, since `t > 0` and `m ≤ λ`. Also `0 < t/m < ε`. Apply the old hypothesis to this same `Q̂,p` and then `MeasureTheory.measure_mono`. There is no need to choose a new finite menu or exponent.

For AH40.4, `Real.div_rpow` and `Real.rpow_neg` turn `C * (t/m)^s` into `(C * m^(-s)) * t^s`. Their positivity/nonnegativity hypotheses must be explicitly proved. The existing B07 positive-multiplier source contains the relevant real-power calculation, but its compact continuous multiplier theorem is not an equivalent replacement for the pointwise bounded-direction interface.

## Module boundary and implementation order

| Planned canonical path | Contract |
|---|---|
| `SecondHost.lean` | One public producer and private norm/normalization helper lemmas. Reuse `HostRefinements.QuadraticNormalization`, pinned real-power and measure interfaces, and only needed tactics. |
| `NativeConsumer.lean` | One anonymous example. Import `SecondHost` and published `NativeOrdinaryFamily.Reference`. |
| `All.lean` | Import only `SecondHost`; do not create a new project-wide aggregator. |
| `Checks.lean` | Import `All` and `NativeConsumer`; print the complete public type and its actual axioms. |

The producer uses `noncomputable section`, `open Set MeasureTheory`, and namespace `CriticalEmbedding.NewBatch01`. The consumer retains AH38's existing open namespaces and scopes: `GlobalEmbedding.Paper`, `GlobalEmbedding.Upgrade`, `CriticalEmbedding.Phase1`, `CriticalEmbedding.Coefficients.Continuation`, `Bundle`, `Manifold`, `Set`, `Filter`, `Topology`, `Module`, `MeasureTheory`, `Measure`, with `ContDiff` and `ENNReal` scoped notation. These are implementation contexts, not extra hypotheses.

AH38 chooses `d,U₀,H,Ψ,z₀` before the metric and marking map. The consumer retains that order, the same neighborhood and closed ball, prescribed Gram normalization, original physical kernels, the original unit estimate, and the same `C₀,ε,N`. It only appends the new `∀ b M` conjunct. It must not select another host, ball or index, or discard the original unit estimate.

## Reuse and native acceptance

[REUSE.md](REUSE.md) records the seven source identities and the earlier library inventory. There are no new external packages or changes to `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`, root coordination files or another owner's source. AH39 stays at one public theorem and three anonymous checks. AH40 is a separate registered leaf.

Root remains the only Git writer and the only Lean/Lake runner, under `/workspace/shared/critical-lean-build.lock`. Only the existing proof, reuse and independent-audit direct agents are used, with no descendants, schedules or automatic wakeups. The original executor's last observation is archived separately; an HTTP 502 before process creation is not a Lean failure and has no command exit code.

Acceptance requires actual strict compilation of the producer and anonymous consumer in author and independently seeded prefixes, source/input identity checks, real `All/Checks` and explicit joint/default `lake build` runs, and a fresh complete public type and `#print axioms`. Only the standard Lean axioms are allowed; no placeholder proof or unchecked premise is accepted. Logs must preserve actual command arguments, exits, toolchain, source/object identities and failures. A default target build alone does not compile every repository source or close the main theorem. A static review or an uncompiled candidate does not count as a native gate.

All publication mutations must use the then-current main as parent, its exact `expected_sha` and `force=false`; no branch creation. Full previous tree entries must remain unchanged. Root and the independent reviewer must perform fresh complete post-publication reads. This phase-one archive also carries AH39's two **actual** post-CAS receipts verbatim, rather than relabeling earlier candidate votes.

**Theorem 1 remains OPEN.** This leaf does not produce the global embedding, installation, infinite-scale convergence or absolute threshold. Work continues after this packet and after this leaf's eventual acceptance.
