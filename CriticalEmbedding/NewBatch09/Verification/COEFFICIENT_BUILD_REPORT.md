# Actual row-input and half-coefficient jet budgets

Scope CB1–4. Compiler base: `239525aa85eddb4a3c1dcd0d220c53b2c5295433`.
Successful receipt SHA256: `1df7f669373649958d83f208a6ad2068480875d730340ce1959a6f43e6c36691`.

## Actual successful processes

| Process | Seconds | Exit | Raw SHA256 |
|---|---:|---:|---|
| lake | 17.19 | 0 | `643dff9931c2e50130a66ca708189c0eed7f45c9a15b63c2c78359a52923d3d2` |
| strict-ShapeRowJetBudgets | 8.01 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-HalfCoefficientJets | 3.85 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-InImageCoefficientBudgets | 5.09 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| strict-CoefficientBudgetChecks | 2.37 | 0 | `8a041b7b60103baf8ac5d293366f0c94e570c18d074b89dc45a44ba40ecd2ac2` |

## Exact final source hashes

| Source | SHA256 |
|---|---|
| ShapeRowJetBudgets | `25a93aea2deef6bdbbd11fcacdf2612542a4343150b8b4199068ded2084c9fcb` |
| HalfCoefficientJets | `91968c6388bdc980b322cf305ffec24ddd33f559a6295003f1e24a1495142a3b` |
| InImageCoefficientBudgets | `048a93b36fcb9a7d406732c926eff7003945d5cf320f7515c033756dc52532ea` |
| CoefficientBudgetChecks | `f0c713fa2fa13bf330ae7736798218591f7da9d9212c826870d8cc0b1ecc4bb3` |

## Verification and exact meaning

The actual Lake command was
`lake build CriticalEmbedding.NewBatch09.Normal.CoefficientBudgetChecks CriticalEmbedding`
and completed 3776 jobs. Four fresh strict source processes followed, all
zero. Eight explicit producer types and sixteen actual axiom queries cover
eight producers, two numerical regressions and six reused exports. Every
query reports exactly `propext`, `Classical.choice`, `Quot.sound` in both
the original Lake locations and fresh strict output. All ten public
declarations are covered; the scanner finds no placeholder or custom axiom.

`Verification/validate_coefficient_budgets.py` independently checks both
versions of the four source snapshots, both actual runners, all five
successful processes, every source-located query and the failed first
receipt. Independent and root executions exit zero. The audit and scan
are `Logs/coefficient-audit.json` and
`Logs/coefficient-source-scan.json`; the mathematical contract is in
`COEFFICIENT_BUDGET_AUDIT.md`.

The first attempt was the second scope of the combined historical driver.
Lake exited one at the coordinate-projection alias in ShapeRowJetBudgets;
HalfCoefficientJets built, but no CB strict process ran. The exact source
and raw log remain archived. The only final source repair unfolded the
coordinate alias with `coord, PiLp.proj_apply` in the existing norm bound.
No signature, quantity or assumption changed. The second standalone CB
runner produced the final five successful commands shown above.

Let rho=norm(bilinearEntries n), M=rho*sum_i R_i, Wentry=rho*T. The actual
full-tensor input tables produce the true entry-operator and forcing-entry
tables. The generated half coefficient has the explicit price

```text
(1/2) * 2^J *
  (2^J * M * slowInverseMajorant ((a^2)^-1) (2^J * M^2) J) * Wentry.
```

The original inverse-jet and adjoint estimates are reused directly. The
actual class condition A(x) in FirstJetClass.firstJets B a, with a>0, is
a premise on the whole window. Rows and forcing retain C-infinity because
the reused quantitative inverse theorem needs it. Every positive scale
delta is allowed, without delta<=1. The original operator-norm full tensor
space is not given an invented Hilbert structure. Empty windows and zero
dimensions remain admitted, and the half factor occurs exactly once.

The same coefficient table combines with the actual image condition to
give the same generated field's exact normalized strain -W. Column tables
are still needed to price that field itself, and one further derivative
order is needed for its velocity. Pointwise injectivity alone supplies no
common a; the actual class/image producers, physical localization, full
velocity/self-Gram, global means, Q04 and Theorem 1 remain open.

## Runtime and evidence scope

Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib remains `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding
remains `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All heavy commands ran
under the one root-controlled `/workspace/shared/critical-lean-build.lock`.
Every strict process used `-j 1 -DwarningAsError=true`, explicit local
outputs and the actual source path. Full argv, timestamps and original
outputs are retained in the scope's receipt. No exit is inferred from an
editor, static plan or a previous dependency build.

The later exact main synchronizations through
`c3d6c9fa51784459d99e52f9c9dc6fd025bea538` changed no existing Lean input,
root entry, Lake configuration or pin. Their immutable Git-blob records
are retained. The sixth publication contains both separately verified IL
and CB scopes; the new SP support scope is excluded. No global theorem
completion is claimed.

## Original failed attempts

### coefficient-first

Compiler base: `eba67350ecbc69fc6fc3c4e7a6b63715015ffce9`. The exact failed sources and actual runner
are retained in this tag's snapshot directory.

* `lake`: actual exit 1, 14.89 seconds; raw SHA256 `34cccd58ed77f1680e9a2a6ee94d79b9eb6a84a98224195c222fb402b9be255c`.
