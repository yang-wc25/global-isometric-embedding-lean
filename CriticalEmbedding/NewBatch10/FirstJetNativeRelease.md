# T19–T27: native first-jet release

The eight registered first-jet theorems and fourteen source modules have passed native verification on Lean 4.35.0, with the repository's ten existing dependency pins. The paper's global Theorem 1 remains **OPEN**. This release proves the interfaces listed below; it does not assert that the global geometric construction has been completed.

## Public interfaces

All names have prefix `CriticalEmbedding.NewBatch10.`.

| Node | Module | Public theorem | Verified role |
|---|---|---|---|
| T19 | FirstJetProducts | span_firstJets_of_smul | Products of a scalar first-jet spanning family and a value-spanning vector family span the actual vector first jets. |
| T20 | FirstJetParameter | hasFDerivAt_firstJet_sum_smul | Computes the derivative in the finite coefficient parameter of the actual value-and-material-derivative family. |
| T22 | FirstJetScalarWeight | span_firstJets_smul_eq_top_iff | A scalar weight nonzero at the point preserves first-jet spanning, including the derivative of the weight. |
| T23 | FirstJetCoordinateChange | span_firstJets_clm_apply_eq_top_iff | A differentiable family of continuous linear target coordinates preserves first-jet spanning when its point value is an equivalence. |
| T24 | FirstJetReparametrization | span_firstJets_comp_eq_top_iff | Reparametrization with an invertible derivative preserves the actual first-jet span. |
| T25 | FirstJetRegularZeros | ae_surjective_fderiv_at_zero_of_firstJet_submersion | A smooth joint first-jet family with parameter jet submersion at bad zeros has regular material zeros for almost every parameter. |
| T26 | EqualDimRegularZeros | ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq | In equal material and target dimension, a smooth total submersion at bad zeros gives the analogous almost-everywhere conclusion. |
| T27 | FirstJetPostcomposition | surjective_fderiv_firstJet_postcomp_of_rightInverse | A pointwise continuous linear right inverse for the derivative of a C² map gives surjectivity of the full postcomposition-jet derivative, including its Hessian term. |

T21 is a registered anonymous spacetime consumer of T19 and T20. The six check modules contain eleven anonymous examples in total. T27 includes a general contract, a rectangular pivot application, the entirely zero-dimensional case, and a nonlinear quadratic example whose Hessian contribution is actually computed as 2.

The eight public declaration heads are byte-for-byte identical to their registered versions. None of the eight producer proof bodies was changed during native acceptance. T25's zero-dimensional check explicitly supplies both arguments to one rewrite; the unused AE binder in that check and T26's zero-dimensional check is renamed from `a` to `_a`. These are recorded proof elaboration and alpha-renaming changes, with no extra premise.

## Actual native gates

The frozen base is commit `49493bf32840d0c663167144b54f886ea71cbeb4`, tree `8ea179cf66ebe82615c7f11523b543ccbed0d24c`. Before and after the joint run, all 11089 existing paths, 123573596 bytes, were verified individually by file mode, byte count, and Git blob identity. The local project was an exact-byte working copy, not a claimed Git checkout.

| Gate | Exit | Elapsed seconds | Warnings / errors |
|---|---:|---:|---:|
| Earlier fixed-source 43-target build | 0 | 427.098918 | 199 / 0 |
| Earlier strict 98-name query | 0 | 3.988138 | 0 / 0 |
| Final explicit 57-target build, 3325 Lake jobs | 0 | 4.042569 | 202 / 0 |
| Final no-argument `lake build`, 2608 Lake jobs | 0 | 1.573227 | 7 / 0 |
| Final strict 106-name axiom query | 0 | 7.806872 | 0 / 0 |
| Final strict eight full public types and axioms | 0 | 2.640651 | 0 / 0 |

The explicit 57 targets are the old 43 plus the fourteen registered source modules. The ordinary-import query imports 56 B10 modules and queries the exact ordered 106 names (98 existing and 8 new). Each actual axiom result is exactly `propext`, `Classical.choice`, `Quot.sound`. The final type output contains no elisions. The source and control checks cover 1554 compilation inputs, 10 package pins, and 19 controls.

Every direct strict invocation uses `lean -j 1 -DwarningAsError=true`. Root alone runs native commands under the existing shared lock. `LEAN_NUM_THREADS=1` is recorded for Lake's ordinary pool and is not asserted to be a universal child-process limit. Strict products are written into new non-search directories; separate `lake build` gates create or restore the normal consumer import products. Lake warnings and reused/restored products are retained as observed, not relabelled as fresh warning-free compilations.

## Revalidation on the new main

While the immutable publication objects were uploading, B01 advanced main to `0063ce8c2c21cc1b75c8de290796997fb3f2e859`, tree `4a44b9b0dd0fe804a4803dd01c236a91743ed8cf`. Its 27 additions (927710 bytes, including six Lean files) are exclusively in B01's existing scope. All 11089 earlier files and every B10 candidate were preserved. Root and independent review read the complete foreign delta; it was restored locally without editing its content.

A separate `joint-57-106-02` then repeated all four gates on that main. The explicit build exited 0 in 8.071592 seconds (202 warning lines); the no-argument build exited 0 in 1.699596 seconds (7 warning lines); the strict 106-name query exited 0 in 11.128704 seconds; the strict eight-type query exited 0 in 2.437066 seconds. Both strict logs have zero warnings, errors, or elisions, and each printed axiom set is the same three standard axioms. All 11116 main files, 124501306 bytes, were verified before and after; all 1560 compilation inputs, ten pins, and nineteen controls were unchanged.

The new receipt is 1023426 bytes, SHA-256 `8c5c9d60fdc6beffba5ba37a494c73bcd71e03e67bce46079a6c57a8120009a7`. The earlier joint01 receipt remains unchanged and refers to its actual earlier base.

## Evidence and failed attempts

The evidence directory is `verification/native-recovery-2026-12-06-02/`. Its publication manifest records original file identities and stored archive identities. Large text records are losslessly gzip-compressed with deterministic timestamp zero; decompressing them reproduces the exact original bytes. Native compiled products are represented by the measured identities in the receipts; generated binaries are not source deliverables.

All unsuccessful attempts remain archived:
- The first fixed-source baseline attempt did not acquire the shared lock and ran no build.
- T22/T23 attempt 01 returned Lean exit 0 but failed the strict record parser because `pp.all` displayed universe annotations on two standard axiom names. New query files retain the exact axiom whitelist and scope `pp.universes false` only to `#print axioms`; type rendering also has an explicit zero-elision check.
- T25 attempt 01 left an unconstrained rewrite parameter in its zero-dimensional check. T26 attempt 01 failed the strict unused-variable linter. Their corrected checks passed in separate attempt 02 directories without disabling the linter.
- R3 and R4 remain **UNKNOWN**. The earlier full-main R5 plan remains **UNEXECUTED**. This new success never replaces a missing historical result.

The final joint receipt is 1019185 bytes, Git `4ccfbf61c7678c0f7795bf0a4c0dd83157a18b3a`, SHA-256 `6d17c572cdd66358ae85a86cbeb831ff86bccd12766234e58b9e7baa96bae3e6`. The independent final audit is 2091 bytes, Git `afd206dfca0d700f96dcf2a6584d1cf719f2206c`, SHA-256 `f2255b0684e31b82ed21ce951350612525055f4cfd264c794d0bad3acbb31c32`.

## Integration boundary

The historic `All`, `PublishedAll`, and `PublishedChecks` contracts remain intact. Consumers import the new producer modules directly. No other owner's source, Lake configuration, or dependency pin is modified.

For B01's material dimension n+1 and normal target dimension n, T25 supplies the applicable conditional almost-everywhere theorem. T26's equal-dimension assumption does not fit that case. T27 supplies the postcomposition-jet differential interface. The actual shared finite-parameter perturbation family, marked normal charts, joint open domains, bad-zero submersion hypotheses, and relative collar requirements remain the original owners' construction obligations. The existing common-parameter selection result can be used after those obligations are discharged.

Publication is a separate main-only compare-and-swap step with an expected SHA and `force=false`, followed by root and independent full readbacks. This document records native verification; it does not fabricate a publication result or a proof of global Theorem 1.
