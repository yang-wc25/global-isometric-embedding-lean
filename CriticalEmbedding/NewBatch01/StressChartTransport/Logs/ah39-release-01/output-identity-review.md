# AH39 output identity review

This note records the proof role's actual read-only inspection after the 17 final native gates. No new Lean/Lake execution was performed for this inspection.

The six author and review objects, respectively Fixed, Consumer, NativeConsumer, SchurConsumer, All and Checks, are byte-identical across these two independently seeded prefixes. Their sizes are 514480, 4264, 6072, 5464, 1392 and 1728 bytes. The corresponding Lake objects have sizes 514584, 4368, 6176, 5568, 1496 and 1832 bytes. Each Lake object is 104 bytes larger and has its own distinct hashes. This archive does not claim equality of all three sets of objects.

The recorded direct-source commands use lean -j 1 -DwarningAsError=true -o <output> <source>, without --setup. The actual six Lake setup files under .lake/build/ir/CriticalEmbedding/NewBatch01/StressChartTransport/ all set package to criticalEmbedding, matching lakefile.lean. Comparing the multisets of printable ASCII strings of length at least four in each pair found one additional criticalEmbedding string in each Lake object.

In the fixed Lean 4.35.0 source, Lean/Setup.lean lines 185-192 define PkgId as String and default package? to none. Lean/Elab/Frontend.lean line 299, Lean/Language/Lean.lean line 504 and Lean/Elab/Import.lean line 166 pass the package setting to the environment. Lean/Compiler/ModPkgExt.lean lines 16-28 and 40-53 describe the exported per-module Option PkgId extension. Package identity metadata is therefore an observed and explainable construction difference. This inspection does not attribute every byte or relocation in the 104-byte difference to a particular field and does not infer semantic equality merely from binary comparisons.

Acceptance of the frozen sources is evidenced by the two strict source compilation streams, the explicit Lake joint build, the default target build and the fresh-process full type/axiom queries, with the per-gate input and artifact guards recorded separately. AH39's actual moving coordinate family still needs its own ContDiffOn hypothesis; this output review does not discharge the caller's geometric input.
