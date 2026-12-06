# AH39 offline candidate 01 — uncompiled

These two text artifacts preserve the first complete proposed producer and anonymous consumer after the stage-one contract publication. They are not Lean modules in the production graph and are not counted as compiled declarations. Both retain their original leading UNCOMPILED comment and terminal LF.

## Exact state

- Stage-one main commit: 56cac98b25024e6971166a75148baad6f2f57331; sole parent 65c851d461d8ae3329d489758d94cd5953f97e90.
- Registered exclusive module paths: StressChartTransport/Fixed.lean and StressChartTransport/Consumer.lean; claim Issue 1 comment 7448951142.
- Stage-one publication/readback record: Issue 1 comment 7449251660, submitted and literally read back by the lead.
- Producer candidate: 4608 UTF-8 bytes, SHA-256 3ccef8108b9040fa1a7510899b7159a642cc61f5d1b3fb574ac1e7c0ad4fa324, Git blob 5295966ce89bf35fefe20db70a5f74b89358af8f.
- Anonymous candidate: 2749 UTF-8 bytes, SHA-256 ad23711b8f0ac819cd5858d52c4e337d2c0d74f0c68c06573764378ba07cd367, Git blob 55e4be8fe793502ab7591d917651d0e4a3e65b15.
- Both registered declaration heads, including the terminal LF, remain byte-identical. The producer head is 1159 bytes / a946528db98bcaa6200bdafc82b9c6f3dfd682c6d19a49ff12e29a237e57c8d7; the anonymous head is 1530 bytes / 59cbf0197d6d028fd75dbec39ea9d1c053d8c665af6a55d49447fa7e48f301d1.
- Actual AH39 Lean commands: 0. Axiom queries: 0. Compiled declarations: 0. Exit status: null. Axiom result: null. Production module files: 0.
- Static reviewer: the existing direct audit agent; the existing proof and reuse agents also inspected the pinned APIs and the actual AH30 interface. Only the lead prepared Git objects. No new agent or descendant was started.

The same execution environment is offline. A second lightweight recovery attempt, a plain pwd, failed before process creation with HTTP 502 Bad Gateway. It did not start Lean or alter files. The last completed root compiler session before the outage was AH38 canonical session 10178, already collected with all successful exits. No new compiler session is being represented as pending or successful here.

The repository tree has no .github/workflows files, and the available GitHub capabilities do not provide a new Lean execution environment. No substitute team, branch, timer or automation was created. Remote content verification is not local synchronization or validation of compiled objects.

## Static findings and precise scope

The producer reduces a moving stress identification j(p) to j(p0) by the source-right inverse relative chart. The all-parameter identity Bfix(p)(J(p)q)=B(p)q yields the two true right kernels for the same covectors. Differentiating this identity at the center yields the correction dBfix[v]q=dB[v]q-B(p0)(dJ[v]q). It is not legitimate to discard that correction merely because q lies in ker(B(p0)).

The consumer invokes AH30 once and retains its exact chart c, pencil L, kernel model (Bfix(p0)).ker, coordinates, central Riesz formula and operator representation. Only the last right-kernel equality is transported back to the moving j(p),B(p). Equality of these right kernels is not an assertion that two Riesz operators are equal.

No extra finite-dimensional or complete Y premise was added. The original AH30 complete type, in MovingPencil/Logs/author-03/Query.log (Git blob ba24240017d5c862cecd9654416d6049759df408), has four universes and the same ten class inputs as the anonymous candidate: D normed, S finite-dimensional inner product, V finite-dimensional normed, and Y inner product. Its Riesz model is the finite-dimensional subspace of S, not Y. Those historical AH30 compiler/query results are not AH39 results.

The lead independently read the pinned Mathlib FDeriv/Basic.lean (blob 751d5886dd05b2b4fec8c64bf87f1bbd1859c7b5). HasFDerivAt.unique needs the Hausdorff structure of Y already supplied by its normed additive group. It adds no nontriviality, finite-dimensionality or completeness premise on D. Open O is used earlier to obtain unrestricted derivatives at p0.

The lead also independently read the pinned Mathlib/Tactic/Linter/HaveILetI.lean (blob 0318bf1305b43ec114eaa88b3d0b5abb7b90a5b3). Ordinary tactic let registers the local CompleteSpace S instance. The existing candidate therefore keeps let, not the earlier conceptual letI suggestion. This was a static advice correction, not a Lean failure.

The producer project import closure has 10 existing modules. Combining it with AH30 gives 28 existing project modules; the two proposed AH39 modules would make 30. The only additional project module beyond AH30's 27 is Foundations.Phase1.BundleKernel. After recursively reading the already pinned 25 globalEmbedding modules, reuse found 44 first Mathlib boundary imports: AH30's published 42 plus Mathlib.Geometry.Manifold.VectorBundle.Hom and Mathlib.Topology.Algebra.Module.Equiv.Submodule. This is a source graph count, not the full transitive Mathlib module count or a local object inventory. No B07/B08 unpublished module is required.

## First real validation after restoration — planned, not executed

1. Inspect the same environment, actual logs and disk state, the latest main and all claims; synchronize exact remote blobs and verify the original pins and the real dependency objects and companions. Preserve every prior failure record.
2. Materialize candidate 01 with its exact bytes as the first attempt, then strictly compile Fixed under the shared build lock, one worker, using a fresh target prefix that cannot be satisfied by a stale AH39 object. Record the exact source hashes, command, raw output, exit and duration.
3. In a fresh Lean process, import Fixed and run a complete #check @CriticalEmbedding.NewBatch01.fixed_row_data_of_moving_stress_chart and #print axioms for that same sole name, with pp.deepTerms enabled. Check the entire statement, including all four lets and the final derivative term; retain raw output without ellipses.
4. Only after the producer's actual success, strictly compile the anonymous Consumer against that same producer object and the already published AH30. The example has no new public name and does not receive an invented second export or axioms query.
5. Obtain the existing audit agent's independent source/consumer/query results with a separate fresh prefix; then run the lead's canonical explicit All/Checks build, default lake build and fresh full query, checking input hashes before and after. None of these commands has been run for AH39.
6. If an actual diagnostic requires a change, preserve this candidate and the real failed log, make a separately recorded attempt, and revalidate. There is a known possible strict-linter issue with names of unused proof binders in the explicit outer forall consumer; it has not been observed by Lean for AH39. Do not silently alter the frozen head or disable warnings.

For the derivative proof, the pinned product-rule order and derivative uniqueness assumptions were checked statically. If the first real elaboration does not unfold the two function spellings in hprod, a local HasFDerivAt type annotation or the global hrow equality can align them without changing any contract. This is a conditional implementation option, not a reported failure or completed repair.

The latest completed B01 proof publication remains AH38 at a69a96586741466ef1421610e27ea22ec6d5e19e. The main theorem is not proved, and this archive does not close a formal node.
