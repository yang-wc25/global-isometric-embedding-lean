# T23 — variable fiber coordinates: complete uncompiled candidate

## Ownership and phase order

This is one **uncompiled offline draft**, not a Lean compilation result. No canonical FirstJetCoordinateChange.lean has been created and no new theorem is accepted.

The active claim is Issue #1 comment [7452132675](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7452132675). The only writable prefix is CriticalEmbedding/NewBatch10/. The original three direct roles remain definitions_bridge, theorem_proof and independent_audit; root alone writes the remote ref and runs Lean. There are no additional agents, grandchildren, branches or automated wakeups.

The exact header, source inventory and CC0–CC7 DAG were published first in [6aae862c](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/6aae862cb5e539d41c8ab7ef46022f37865edd2a). Root performed the actual full postpublication read at 05:25:01 UTC and the independent reviewer at 05:25:26 UTC on 2026-12-06. Only afterwards, at 05:26:02 UTC, did root authorize this single complete body. The two actual postpublication receipts are carried in this archive unchanged: 2472B/Git 106c05a07b75b55784898519d1c27764170d8b6b and 975B/Git da2490efc80868b5aee1f91761528d2a67a82ae6.

The preparation checkpoint at 05:31:14 UTC had main 6aae862cb5e539d41c8ab7ef46022f37865edd2a, a complete nontruncated 10899-blob tree and all 562 Issue comments. The prior comments were preserved byte for byte. A new B01 correction, 7452314340, affects only its own handoff wording and has no T23 claim overlap.

Before proposing the archive commit, fresh main advanced to 6f06d59f61eda1506c36e9dda9ea482a30c4727d. Root read that commit and the complete new tree: 13 B01 documentation additions/134047B, 10899 to 10912 blobs, no changes or deletions to old paths. README, STATUS and MANIFEST were read in full. They confirm no new claim, Lean source or theorem and explicitly preserve T23 ownership. All 562 comment bodies remained identical. This archive is based on that new main and preserves those additions; the earlier preparation checkpoint above remains a historical snapshot.

## Exact source identity and statement

FirstJetCoordinateChange.lean.txt has 2405 UTF-8 bytes, 56 lines and exactly one terminal LF.

- Git blob: 8d99c58f33fb6cdd1301237934378f9d1283ccce.
- SHA-256: 7979a71e5446e7e4f19e64777adf01f57b70ae4eeba72cea11639d3f364f337c.
- Frozen header: 566B, Git 0d60f89f75598df62f5de7656e73644b48290d38, SHA-256 6299877bb99211a8940b361fa0a92654ad07cd1eb69e4168aea7b0af4cd4e61b, appearing once.
- One proposed public theorem: CriticalEmbedding.NewBatch10.span_firstJets_clm_apply_eq_top_iff.
- One public import: Mathlib.Analysis.Calculus.FDeriv.CompCLM.
- No named private declaration, anonymous example, Checks module, custom structure or new equivalence API.
- The local proof binding he_apply is not a top-level declaration.
- One written #print axioms directive, zero executed axiom queries.

The full frozen statement remains:

```lean
theorem span_firstJets_clm_apply_eq_top_iff {X F G ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : X → F →L[ℝ] G) (g : ι → X → F) (x : X)
    (hA : DifferentiableAt ℝ A x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hAx : (A x).IsInvertible) :
    Submodule.span ℝ (Set.range fun i ↦
      (A x (g i x), fderiv ℝ (fun y ↦ A y (g i y)) x)) = ⊤ ↔
    Submodule.span ℝ (Set.range fun i ↦ (g i x, fderiv ℝ (g i) x)) = ⊤
```

The source, fiber and target are arbitrary real normed spaces, with exactly the six displayed caller instances. The index may be empty. There is no completeness, finite dimension, nontriviality, finite-index or inhabited-index requirement. The explicit existing proposition (A x).IsInvertible supplies a pointwise continuous-linear equivalence; it does not assert a differentiable inverse field near x. The same A and x are used for every column.

## Proof mechanism and static checks

Unpack the pointwise invertibility witness into e and the equality of its forward continuous-linear map with A x. For the derivative block use P = (refl R X).arrowCongr e, and for the lower block use T = (fderiv R A x).flip. The existing skewProd gives

    E(v,D) = (e(v), e composed with D + [h maps to DA(x)[h](v)]).

Its existing inverse subtracts the lower block evaluated at e.symm(w) before applying the inverse derivative block. Thus the lower term always uses the original value v.

For each original index i, hjet proves E(jet i) equals the actual jet of y maps to A y (g_i y). The value component evaluates the witness equality at g_i(x). After extensionality in the derivative component, the first calc step evaluates that same equality at Dg_i(x)[h]; the second step is precisely the reverse of fderiv_clm_apply hA (hg i), evaluated at h. The original function A and its derivative are not replaced by a constant.

The two directions of hrange use the same original i. Existing span_image_linearEquiv and map_eq_top_iff then transport the exact span=top condition. The argument also covers empty generating families and trivial spaces through the same equivalence.

Root and all three roles reviewed the same full candidate. Their exact raw receipts are embedded in REVIEW.json:

| Role | Receipt bytes | Receipt SHA-256 |
| --- | ---: | --- |
| Author | 1049 | c5a072ea0b7b96a8c371066b69c0e7d089d585f8aab778ec492661bd6addb6b4 |
| Definitions/reuse | 1232 | 84dfb7ef66cc5c786c29af9975b16c37ab21d01fdbd083409f3a08fdcfe498b9 |
| Independent audit | 1662 | d3fbc40ee1c197ec9519935a707d903b374daf7d2a28fee53054ff06a8d55660 |

No concrete static error was found. This finding is not elaboration or kernel acceptance. The first native-sensitive point is hjet's second component: definition reduction through arrowCongr/refl, flip, skewProd and pointwise continuous-linear-map addition. Full type inference, coercions in range/image and span/map, public visibility and the actual axiom output remain pending.

The independent reviewer initially tried one loose-blob read before root had created that object; it returned 404. That review used the complete root-transmitted bytes and independently verified their hashes. It is not recorded as a remote-source read or a Lean failure. A separate root metadata-inspection script briefly tried to parse a Markdown STATUS file as JSON; the selector was corrected, with no source change or remote mutation. Both events are preserved in REVIEW.json.

## Source reuse and mathematical limits

The already-published inventory contains 51 distinct selected full inputs totaling 978613B: 21 Mathlib import witnesses (479676B), 25 project inputs (139497B), one external GaugeProduct (6224B), the Foundations reuse inventory (31323B), the fixed paper (262476B), and two additional boundary sources (59417B). The project inputs include 21 canonical files, one of them an aggregate, and four uncompiled B01 texts. Twenty verified public import edges connect the 21 Mathlib witnesses. These are selected inputs, not a complete dependency closure or a count obtained by summing reviewers' requests.

The phase-one root provenance was 32 fresh inputs/496648B plus 19 preserved prior full inputs/481965B; the independent phase-one audit refetched all 51. This body phase required no extra source beyond that frozen set. Mathlib stays pinned at 56a005855ea17e0b0958f73ec801ae140b0a1679. No external source was newly copied or imported, and no Lake configuration changed.

For a non-scalar example, A(y)(v1,v2)=(v1+y*v2,v2) at x=0 preserves a constant e2 column's value but adds derivative h*e1. This transverse term cannot be represented by a common scalar weight. Four columns e1,e2,y*e1,y*e2 still span all jets on both sides.

The published phase-one plan (Section 6) and REVIEW.json record counterexamples to universally deleting pointwise invertibility, hA, hg or the common-A condition. A bounded algebraic bijection c00 with the l1 norm to c00 with the l2 norm has no continuous inverse; its full original affine jet family transforms into an image omitting (0,id), so bare bijectivity does not suffice in the stated generality. These are mathematical boundary checks, not compiled results, and do not claim each assumption necessary for every particular family or a counterexample to Theorem 1.

Actual normal-bundle coordinate representatives still need a common-open-set or germ equality. Equality only at x does not identify their derivatives. Any source-chart change needs its actual chain rule. Global finite coefficient data, relative collars, uniform buffers and common-parameter Sard obligations remain with original Reference R02.b/L15–L16 claim 7415607827. This local lemma supplies none of those missing producers.

## Actual runtime state

The original executor's latest warranted manual pwd probe completed with HTTP502 before process creation at 05:31:14 UTC on 2026-12-06. The original diagnostic was 348B, SHA-256 8ad8daf1a14adbc483a754d4e18771b85a4051bf9b67a88bf4cf6290863c04b7. Its internal endpoint is omitted from the archive.

T23 has zero actual Lean commands, Lake commands, type queries or axiom queries. There is no Lean exit code for this candidate. The candidate's written #print axioms is not output.

T18's earlier round 2 really succeeded, but its postpublication round 3 remains UNKNOWN. The failed later lookup of session 84598 recovered neither a process exit nor a log. On recovery inspect the original round-3 receipt, logs, processes and objects before retrying or overwriting anything. Prior success is not a substitute for this unresolved execution.

B10 published names remain 98 and the last fresh joint native coverage remains 96. PublishedAll's legacy 91-name scope is different again. T19 and T20 each retain two uncompiled texts; T21 and T22 each retain one. Theorem 1 remains OPEN and no fatal counterexample has been validated.

## Pending native gates and continued work

Root must use the original shared lock /workspace/shared/critical-lean-build.lock and strict Lean options -j 1 -DwarningAsError=true. Preserve every attempt's exact source, output and exit status.

The pending checks are the strict producer; a fresh single-import observer showing the complete type of @CriticalEmbedding.NewBatch10.span_firstJets_clm_apply_eq_top_iff with pp.all/pp.deepTerms; the actual #print axioms output; the 44 explicit targets listed in REVIEW.json; and default lake build. The 44-target build is not a fresh joint all-98-name axiom query. No uncompiled T19–T22 module is an import dependency of this candidate.

Only actual successful native acceptance permits promotion to the canonical .lean path and an increment of verified declarations. A source scan, static review, documentation update or archived draft cannot do so. The exact global theorem, every dependency, default build and actual standard-only axiom report remain the final release gate.

Continue the authorized work after this archive. Use only the original three direct agents, preserve existing owners, and register any next complementary node only after fresh main/claim inspection, reuse inventory and a frozen phase-one DAG. Neither the executor outage nor this archive meets the user's stopping conditions.
