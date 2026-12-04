# Common numerical witnesses and smooth coefficient availability

This continuation retains window **#4/10**, restricted to `CriticalEmbedding/Coefficients/`. It extends the published first continuation at `0577312e4abd5a7891a4d02c24dfb2584d6b885b`; it does not replace the original claim or reuse ledger. The second source snapshot is specified byte-for-byte in [Validation2.json](Validation2.json): **45 proof modules, 128 queried theorems, and one separately counted coordinate construction**. [SecondAll.lean](SecondAll.lean) is an isolated build target. The shared root entry, Lake files and public dependency graph are unchanged.

The prescribed-metric endpoint remains unproved. In particular, a successful default build of the present root entry checks the target definition; it does not exhibit a proof of the existential absolute threshold or an embedding for arbitrary independently prescribed metrics.

## Fixed sources and reproducibility

All manuscript references below use the [fixed TeX source](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex), commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The actual runtime is Lean 4.35.0, mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and `globalEmbedding` `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The prior source and license findings remain in the repository reuse records. No new library or Lake pin was introduced.

After resolving the pinned dependencies, the relevant commands from the repository root are:

```sh
lake build
lake build CriticalEmbedding.Coefficients.Continuation.SecondAll
lake env lean -j 1 CriticalEmbedding/Coefficients/Continuation/SecondAxioms.lean
python3 CriticalEmbedding/Coefficients/Continuation/verify_sources.py CriticalEmbedding/Coefficients/Continuation/Validation2.json CriticalEmbedding/Coefficients/Continuation/Logs/second-prepublish-axioms.log
```

The last command validates the exact source blobs and the actual kernel output. `SecondAxioms.lean` names all 129 exported declarations, distinguishing the 128 proofs from `globalAtlasCoordinates`. Each development attempt has its original log and, when the process completed, an exit receipt. A failed elaboration can print a downstream `sorryAx`; those attempts are retained as failures. The interrupted command session is recorded in [second11-session-interruption.json](Logs/second11-session-interruption.json), and its missing completion is not counted as a successful build. Successful replacement runs have separate log names.

The complete postpublication readback and recompilation of the preceding 100-file release are preserved in [Publication0577.json](Publication0577.json) and the `postpublish-*` logs. These are actual postpublication results, not a relabeling of its prepublication build.

## Numerical election: one integer array and one joint tuple

The high-fanout numerical conclusion is `integralRowsSeparateAnglesAndTangentsInOpen`. For every `n > 0`, with `p = n / 20` and `L = 7 * n / 5` in natural arithmetic, every supplied nonempty open class of normalized real old rows contains the normalization of **one** integer array indexed by `Fin (2*n) ⊕ Fin (2*n)`. Its two positive normalization scales may differ. On the original integer numerator array, every maximal row minor is nonzero, every prime-field nonzero vector has at least `L` nonzero readings, every distinct pair of period-`2π` angles has at least `L` distinguishing characters, and every nonzero real tangent has fewer than `p` zero readings. The same matrix witnesses all four clauses. This is the integer and character portion of [1123–1196](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1123-L1196).

| Dependency layer | Actual source and export | Construction performed |
|---|---|---|
| Finite probability | `FiniteFieldDetection`, `DetectorConcentration` | Uniform readout fibers, independence of the actual product rows, exact means, Hoeffding bound and a finite simultaneous election. |
| Small and large primes | `SmallPrimeDetection.existsSmallPrimeResidueArray`; `LargePrimeDetection.existsLargePrimeResidueArray` | The required arrays for primes at most 100 and above 100, with the stated natural-number floors. |
| Open integer approximation | `FullSparkDensity.fullSparkRowsOpenDense`; `PrimeResidueFullSpark.primeResidueFullSparkInOpen` | Nonzero row minors form an open dense class; CRT approximates within the given open fiber while preserving finitely many residues. |
| Finite exceptional primes | `PrimeMinorDetection.rowMinorPrimeFactors`; `TwoBatchIntegerElection.integralRowsInOpenDetectEveryPrime` | The first batch is fixed before computing the nonzero product of its actual integral minors. The second batch then handles that product's finite exceptional prime set. |
| Actual torus and real directions | `TorsionCharacterDetection`, `TorusCharacterDetection`, `TangentCharacterDetection` | Prime torsion, finite-order and arbitrary-order characters of the same integer array, followed by actual real tangent readings. |
| Joint masters | `MasterTemplateElection.electMasterTemplatesInJointOpen`; `CommonNumericalElection.commonNumericalElection` | One denominator per master for its elementary entries and all named rational linear templates; successive open slices of the same joint window. |
| Physical directed shifts | `RestoredDirectedShifts.commonNumericalElectionRestoredDirected` | After the row scales are known, precompose the physical denominator forms with the actual positive diagonal shift equivalence, and choose the final shift in the same normalized open fiber. |

`HasNumericalSeed n T W` explicitly requires a feasible point **on the actual rational template graph** inside `W`. It cannot be replaced by ambient `W.Nonempty`. The restored conclusion keeps `A`, both old scales, all master integers and their exact identities unchanged. `restoredDirectedReading` scales the whole old reading, including its directed shift multiplying the same incident scalar. The denominator condition is on the restored physical shifts. The remaining identification of the actual old flags and master layouts is separate from this proved joint election. See [NumericalElectionReview.md](NumericalElectionReview.md) and [SecondReview.md](SecondReview.md).

`PhysicalCharacterReadings` identifies the integer character of `Ψ(x)/s mod 2π` with the quotient of its single scalar lift and differentiates that actual lift. `MaterialCharacterSpan` and `MaterialCharacterDualImage` identify the span of readings from any chosen nonzero maximal minor with the transpose image of the **same** differential `dΨₓ`; its dimension is the rank of `dΨₓ`. These statements allow deficient and varying ranks. They do not assume that the slow map is an immersion or trivialize the material tangent bundle. This supplies the literal image in [857 and 1322–1325](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1322-L1325).

## One raw parameter before the support entry

`CountableCutoffLibrary` selects actual smooth compactly supported masks before later compact-in-open requests. `PreselectedSiteCutoffs`, `PreselectedCopyPartition` and `PreselectedSelectorPlateau` preserve the actual finite closed-support intersection conditions, normalized partitions and larger selector plateaus. The selector is required to equal one near the **whole funded support** when this is the compact set supplied to the theorem.

`VariableLengthMenus` uses a countable tagged union over all finite lengths. Its supplementary parameter dimensions can vary with the chosen entry. `DependentCommonElection.existsCommonOldForDependentMenus` performs Fubini separately in `R × D k`, intersects the resulting conull sections in the common old parameter space `R`, and selects one old tuple before any fitting entry `k` and its later positive-measure detector region. The `D k` are never identified with a single Euclidean space. This is the required order of choices in [1232–1248](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1232-L1248).

The genuine global perturbation arrays are the existing `Incidence.FiniteJetAtlas` and `FiniteJetParameters`. `GlobalJetAtlasParameter` constructs their actual continuous linear first-jet evaluations and verifies the parameter derivatives. `GlobalJetAtlasCharts` and `GlobalJetAtlasChartRank` transport those actual jets to material charts. `GlobalJetIncidence.globalAtlasIncidenceProjectionNull` combines this with ancillary coordinates that are held fixed. It needs no globally injective material chart and no supplied global Whitney map.

`AffineGlobalJetFamily` further uses an arbitrary prescribed smooth base tuple `f₀` and the actual fields `f₀ i x + finiteJetField A p i x`. It proves joint smoothness, the exact derivative splitting and fixed-mark parameter surjectivity at every `p`. The base tuple, finite atlas and original parameter array remain the same throughout. The local null-projection bridge still requires the actual stratum's normal equation and paid vertical codimension; it does not manufacture an algebraic stratification.

## One smooth measuring solution, with all later finite orders

The actual operator in `SelectorCoupling` is built from the finite sites, their receiving scalar names and their color profiles. Its solution is the actual inverse of `id - ε L(x)` applied to the given vector `b(x)`. Cycles among receiving names are allowed. `SiteAmplitudeCoupling` checks the grouping using the real Incidence site amplitude; when profiles depend on color, grouping retains both the color and receiver.

`SelectorJetElection.existsPositiveSelectorCouplingWithGlobalJets` chooses one positive coupling for the specified finite jet order, closeness tolerance and finitely many strict compact-mark windows. `SmoothSelectorAvailability.smoothSelectorAvailability` strengthens the availability quantifiers for smooth input:

```text
one finite material atlas and one ε > 0
  → the same actual solution is C∞ on [-ε, ε] × M
  → its exact named equations and every supplied strict window hold there
  → for every r : ℕ, one Cᵣ > 0 bounds all actual chart derivatives of orders ≤ r
```

The interval, atlas and fields are chosen **before** `r`; the bound may depend on `r` and on the compact material data. No absolute bound in `M` is asserted, and no infinite sequence of shrinking couplings is used. This is the finite-order availability required at [1465–1476](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1465-L1476). The actual held-kernel, pulse and angular strict-window producers must still be supplied at application time.

`MaskedKernelFloor.compactMaskedKernelFloor` supplies a concrete part of [1436–1450](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1436-L1450). For the same fixed list, a zero-mask budget leaves enough surviving labels. Detection by every corresponding baseline sublist gives a positive actual masked square sum. Compactness of the **closed unit-kernel set** then gives a positive common Gram floor. No positive mask is inverted, and the kernel rank need not be constant for this compactness argument.

## First open producers and the precise audit boundary

The first missing earlier producer for this numerical chain is still [1051–1085](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1051-L1085): construct a common nonempty real numerical open class meeting the **named template graph**, together with the required fiber-codimension bounds for every permitted sparse relation, deletion and fallback pattern. A schematic output is `∃ W, IsOpen W ∧ HasNumericalSeed n T W ∧ ∀ η ∈ W, requiredFiberBounds η`. This is an unproved required output, not an added assumption in a main theorem.

For [1199–1230](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1199-L1230), supply a countable covering by actual normal equations with the vertical tangent-kernel identity and codimension exceeding the corresponding marked-host dimension. The checked jet and measure arguments can then consume those objects. The support layout still depends on the earlier genuine good hosts, finite multiplicity and eligible compact cores; those have not been replaced by abstract masks without geometric provenance.

The real fixed-plane and complex moving-plane quantifiers are different. `MaterialPlaneTransport` proves actual simultaneous Gram congruence, the fixed `-I` equation under orthogonal changes, and an ambient isometry between equal-dimensional real subspaces. A full reduction must still carry the actual elementary expressions and permitted formal coefficient spaces along those changes. Countably many dense numerical open sets alone do not furnish a common open set suitable for the integer election.

`MovingImageCounterexample` is an independent check of a proposed compactness step, **not a counterexample to Theorem 1**. Its continuous diagonal families have restriction rank strictly above 90% of the current image dimension at every parameter, but have positive unit-vector eigenvalues arbitrarily close to zero on a compact interval. The source proves an explicit negation of a common positive lower bound for all such positive eigenvalues. It does not claim to formalize an ordered singular-value function. A repair that asks for a fixed rank threshold on every rank branch must first re-establish that stronger incidence bound; assuming it would bypass the open producer. The full review and repair bill are in [SecondAudit.md](SecondAudit.md).

These gaps do not stop further isolated proofs. Subsequent work continues in the same owned directory, with exact source snapshots and real compilation receipts, while preserving the unweakened global endpoint and its dependency obligations.
