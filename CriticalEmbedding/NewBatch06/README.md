# New batch 06: actual two-column spectrum and transverse-plane helpers

This directory supplies independently proved finite-dimensional and calculus
interfaces for the fixed manuscript's signed-pencil argument. It does not
contain a proof of the global isometric embedding theorem. In particular,
the shared root entry still only defines its target proposition.

## First verified source group

| Source | Result |
|---|---|
| GramSpectrum | Actual Hermitian UJUᴴ, rectangular nonzero spectrum, characteristic polynomial with ambient zero modes |
| SpectralRatio | Explicit signed roots, ratio identity, derivative at a crossing with varying determinant |
| GramEigenvaluePair | Identification with the same operator's actual signed spectral values; no prescribed branch formula hypothesis |
| SpectralRatioSmooth | Cⁿ regularity on positive determinant and persistence of positive ratio derivative |
| TransversePlane | Actual S+iJ Hermitian block, determinant, complex positive definiteness from same-frame readings |
| TransversePlaneRestriction | Independent pair and zero bilinear restrictions on its entire real span |
| TransverseSpectralCurve | One interval retaining the actual plane tests and positive derivative of R itself |
| Inertia | Rank≥2k+1 implies a (k+1)-dimensional positive subspace for one sign; rank≥9 specialization |
| GramTransport | Actual CFC square-root Gram and coordinate pullback invariance of signed spectrum and ratio |
| Checks | Independent nonzero/degenerate/varying-determinant examples; all public signatures and theorem axioms |

These ten sources contain 15 definitions and 60 proved theorems, including
seven independent concrete checks. No source in this group contains a
proof placeholder or custom axiom. Every source hash has a successful strict
Lean check. The final independent audit printed all 75 public signatures
and all 60 theorem axiom lists; its union is exactly `propext`,
`Classical.choice`, `Quot.sound`. See `AUDIT.md` and the original logs it links.

The explicit Lake target, the actual default Lake build, and a fresh strict
axiom check all completed with exit 0. The explicit target reported 2827 jobs
and the default target 2608 jobs. Their exact commands, durations, immutable
source hashes and full outputs are recorded in `VERIFICATION.md` and the
linked prepublication logs. Pending later consumers are not counted here.

## Reproduce the checks

With the repository's pinned toolchain and dependencies available:

```sh
python CriticalEmbedding/NewBatch06/verify_first_batch.py
```

The script runs the explicit `CriticalEmbedding.NewBatch06.Checks` target,
then the actual default `lake build`, then a fresh strict Lean invocation
printing every theorem's axioms. It records exact commands, exit statuses,
all ten source hashes before and after, and the permitted axiom union.
`--toolchain-bin` may select an already installed matching Lean 4.35.0 binary
directory. No package or root Lake configuration is changed.

For direct manual checking:

```sh
lake build CriticalEmbedding.NewBatch06.Checks
lake build
lake env lean -j1 -DwarningAsError=true CriticalEmbedding/NewBatch06/Checks.lean
```

## Ownership and integration

`DAG.md` fixes the small dependency graph, `CLAIM.md` records scope changes,
and `REUSE.md` records direct APIs and the wider reuse inventory. The original
team's frame selection is reused; the withdrawn duplicate selection is not
published. Positive Lagrangian completion, positive Gaussian/Hessian
production, actual ordinary Schur opening and the physical angular curve
remain with original window 6. The universal real-pencil obstruction and
the unrestricted embedding theorem are still separate open obligations.

Next-batch files and plans, when present, are not included in the first-group
counts above. `NEXT.md` gives their precise consumer interfaces and boundaries.
Their success must be supported by their own actual build and axiom records.

## Second verified source group

The physical consumers are now independently checked in `ContinuationChecks`:

| Source | Result |
|---|---|
| PhysicalGram | Same H,X,F with HX=F imply the actual symplectic compatibility and weighted Hermitian Gram equality |
| ConjugateInertia | Realize the inertia sign with simultaneous conjugation of the same physical columns, or one common b₂′=±b₂ |
| PhysicalPairRestriction | Contract the same large tables by the elected real pair and identify the actual two-column block |
| QuadraticRatioBracket | Produce an explicitly quadratic irrational, positive endpoint margins and one derivative floor on the same closed noncentral plane interval |
| SelectedFrame | Directly call the original published frame producer once and retain its witnesses through the spectral window |
| ContinuationChecks | Two independent actual physical-column examples and all second-group signatures and axiom reports |

This group has seven definitions and 28 theorems, including its two checks.
All 35 signatures and all 35 transitive axiom lists were individually verified;
only the same three standard axioms occur. The explicit Lake target, actual
default Lake build and fresh strict audit also exited 0. See
`CONTINUATION_AUDIT.md`, `CONTINUATION_VERIFICATION.md` and
`verify_continuation.py` for exact scope and reproducible evidence.
The later physical-ratio germ, unique-center and compatibility/election
consumers remain separately counted; these groups do not prove Theorem 1.

## Third source group: actual weighted spectrum and a unique center

| Source | Result |
|---|---|
| PhysicalPairSpectrum | Identify the same square-root-weighted physical operator's signed spectrum and ratio; transport the ratio germ and derivative from eventual interpolation without assuming a smooth square root |
| SpectralCenter | Use a true endpoint bracket and positive derivative floor to obtain one interior solution, uniqueness on the whole closed interval, and a quantitative inverse bound |
| SpectralConsumersChecks | Check all six public signatures and their individual transitive axiom lists |

These are one definition and five proved theorems. The independent strict
audit checks all six names and finds only the standard three axioms; exact
source hashes and raw output are in SPECTRAL_CONSUMERS_AUDIT.md.
The reproducible full sequence is verify_spectral_consumers.py. Its actual
explicit Lake, default Lake and fresh strict check all exited 0 with
unchanged source hashes and exact six-name matches. See
SPECTRAL_CONSUMERS_VERIFICATION.md and its complete raw logs. No pending
compatibility, frame-election or Hessian adapter enters these counts.

## Fourth source group: physical compatibility and the same elected plane

| Source | Result |
|---|---|
| PhysicalCompatibilityChart | Identify the actual complex right chart from the original real-linear position and covector maps; derive its -4 Im T01 slope and unique finite root |
| PhysicalCompatibilityForms | Construct the actual alternating compatibility forms and transfer their independent readings under simultaneous conjugation |
| PhysicalLeftRestriction | Show real left restriction commutes with forming the same complex right columns |
| PhysicalPlaneElection | Select one original or conjugate table and one frame, retaining a quadratic center, uniform spectral floor and actual compatibility on the same interval |
| PhysicalElectionChecks | Independently verify a complete -4z physical example and all twenty public signatures and axiom lists |

This group has nine definitions and eleven theorems. Its explicit Lake,
default Lake and fresh strict process all actually exited 0. All twenty
printed signatures and axiom lists match the exact public names; only the
three standard axioms occur. `PHYSICAL_ELECTION_VERIFICATION.md` records
the commands and preserved diagnostics, and `PHYSICAL_ELECTION_AUDIT.md`
records the mathematical and independent kernel checks. Reproduction uses
`verify_physical_election.py`.

Right-pair independence, the final right election, smooth physical-root
continuation and Hessian interpolation have their own later source group.
The production of the initial physical rank and independent readings,
the Schur-opened family and the unrestricted global theorem remain separate
obligations. The shared target proposition is still not a proof.

## Fifth source group: one right election and local physical realization

| Source | Result |
|---|---|
| PhysicalRightIndependence | Positive real physical Gram rank forces independence of the given real right pair |
| PhysicalRightElection | One common right sign and left frame retain the original quadratic center and actual complex simple-root chart throughout the elected interval |
| PhysicalCompatibilityContinuation | The four evaluated matrix families produce smooth physical contraction tables and one nearby compatibility-root graph |
| PhysicalHessian | Reuse the original marked-phase producers to construct actual positive symmetric interpolating Hessians, also smoothly in parameters |
| PhysicalSpectralRealization | Produce one local H at the same interior point and identify its actual signed spectrum, ratio germ and derivative with the same selected plane |
| PhysicalRealizationChecks | Check every one of the seven public theorem signatures and transitive axiom lists |

All seven statements were individually strictly compiled, then checked
together by actual explicit Lake, default Lake and fresh strict commands,
each with exit 0. The six source hashes stayed fixed and the seven exact
axiom reports contain only the standard three axioms. See
`PHYSICAL_REALIZATION_VERIFICATION.md`, `PHYSICAL_REALIZATION_AUDIT.md`
and `verify_physical_realization.py`.

The H in PhysicalSpectralRealization is valid on a neighborhood of the
specified interior point. The subsequent inner-bracket and elected-chart
consumers provide their own verification; their interval conclusions are
not attributed to this fifth group.

## Sixth source group: the elected chart and the same closed spectral window

| Source | Result |
|---|---|
| InnerSpectralBracket | Shrink a closed bracket into a neighborhood of its existing center, keeping that center and constructing new strict margins |
| PhysicalSpectralWindow | One produced H realizes the actual signed spectrum and ratio throughout the new closed interval, with the same center and quantitative inverse bound |
| ElectedPhysicalSpectralChart | One right election and one physical window retain the original right pair, common sign, left frame and quadratic center; the actual right chart and actual weighted spectrum coexist on that interval |
| ElectedSpectralChartChecks | Check all three exact public signatures and transitive axiom lists |

The three production theorems and four checked source files passed the
complete explicit Lake, default Lake and fresh strict sequence. All three
exact axiom lists contain only the standard three axioms. The independent
audit, full command receipts and reproduction script are
`ELECTED_SPECTRAL_CHART_AUDIT.md`, `ELECTED_SPECTRAL_CHART_VERIFICATION.md`
and `verify_elected_spectral_chart.py`.

Physical-root continuation, Gram persistence and the spectrum after that
continuation are a later verification group. Their validity is not inferred
from this same-center election checkpoint.

## Seventh source group: spectrum on the same continued physical root

PhysicalRootHessian has two proved consumers: one positive interpolating H
for a given physical root, and joint production of g then that same H.
PhysicalGramPersistence preserves the actual position-column independence
and actual positive Gram using only the position continuity at the mark.
PhysicalRootSpectrum combines them once, retaining joint local root
uniqueness, the actual weighted Gram, signed spectral values and ratio.

The three production files and PhysicalRootSpectrumChecks have completed
actual explicit Lake, default Lake and fresh strict verification, all exit0.
All four exact public signatures and all four transitive axiom reports match,
with only the standard three axioms and unchanged source hashes. See
PHYSICAL_ROOT_SPECTRUM_VERIFICATION.md, PHYSICAL_ROOT_SPECTRUM_AUDIT.md and
verify_physical_root_spectrum.py. Later regularity, derivative-floor and
central-slice consumers are separate scopes and are not counted here.

## Eighth source group: actual regularity and signed derivative floors

PhysicalSpectralSmooth proves that actual weighted signed spectral values
and their ratio inherit any real C^n order from the physical Gram germ,
with no smoothness assumption on H or its matrix square root.
PartialDerivativeFloor proves local persistence of a positive actual
signed slice derivative, and persistence of a prescribed strict floor
over one compact central guard. Empty guards remain covered.

The three-source group has actual explicit Lake, default Lake and fresh
strict exit0, unchanged source hashes and exact three-name standard-three
axiom reports. See SPECTRAL_REGULARITY_VERIFICATION.md,
SPECTRAL_REGULARITY_AUDIT.md and verify_spectral_regularity.py.
PHYSICAL_FAMILY_HANDOFF.md records the still-missing same-frame geometric
readings needed by the later common physical window; it is a dependency
record, not a completion claim for the unrestricted theorem.

## Same-root central slice and uniform parameter window

PhysicalRootSlice and PhysicalRootWindow form the ninth verified group:
the same actual weighted ratio has the elected central germ, and one
continued root/Hessian yields common endpoint margins, signed derivative
floor, unique target time and residual bound on a fixed inner interval.
Their exact two-name complete build and independent audit are documented
in PHYSICAL_ROOT_WINDOW_VERIFICATION.md. No joint geometric X/F producer
or global theorem proof is supplied by these conditional consumers.

## Uniform physical spectral magnitudes

PhysicalSpectralBounds obtains common positive lower and finite upper
bounds for both signed values of the actual weighted operator on a compact
time set and one closed parameter ball. Its one-name/two-source complete
gate and preserved initial failure are documented in
PHYSICAL_SPECTRAL_BOUNDS_VERIFICATION.md. The exact existing compact
reserve is reused once; no regularity of H or its square root is added.

## Same-root window with uniform actual spectral prices

PhysicalRootReserve retains H15's complete explicit input block, calls
H15 and H16 once each, and places their unchanged witnesses and conclusions
on one positive closed parameter ball. Its one-name/two-source complete
gate and independent audit are in PHYSICAL_ROOT_RESERVE_VERIFICATION.md.
Smooth time selection and arithmetic/nonresonance remain later consumers.

## Twelfth source group: same-source certificates, time and divisors

The two complete crossing certificates, same-statement E1 proof refactor,
two smooth-time results, two arithmetic estimates and physical divisor
consumer have each passed their separate full gates. The combined
PhysicalClosureChecks target also passed actual explicit/default Lake and
a fresh strict10-signature/10-axiom check, with only standard axioms and
nine immutable source hashes. See PHYSICAL_CLOSURE_VERIFICATION.md and
PHYSICAL_CLOSURE_AUDIT.md. Seven theorems are new; the three existing
election names are rechecked, not recounted as new. H25/H26/H27 and the
actual upstream geometric producer remain outside this verified group.

## Thirteenth source group: actual physical readings

H25/H26/H27 have separately actual strict success and a combined explicit
Lake/default Lake/fresh strict3-name gate, all0. The same fixed-material
frames give the four smooth matrices and their actual central reference
identities; the moving-material consumer derives true material partial
regularity from the original joint shape. PHYSICAL_READINGS_VERIFICATION.md
and PHYSICAL_READINGS_AUDIT.md retain precise hypotheses and geometric
identification boundaries. H28/H29 and globalTheorem1 are outside this scope.


## H28–H30 actual input gate complete

Three proved conditional bridges / four checked sources: physical Riesz
left reading, actual fixed-material input germs, and same-certificate
quadratic spectral inputs. Actual versions/explicit Lake/default Lake/
strict native queries all exit 0 (0.064/17.155/5.761/2.388 seconds); only
standard axioms. All real first failures and pre-Lean storage failures
are retained. See PHYSICAL_INPUTS_VERIFICATION.md. H31 has first strict
0/4.832s, but its new combined release check is not yet complete.
The global target is still a proposition definition, not a proof.


## H28–H31 complete same-material release gate

The four new declarations now pass the real six-source combined gate.
See PHYSICAL_MATERIAL_VERIFICATION.md and its exact source/signature/
standard-axiom logs. H31 uses the same H29 raw data, one H30 center and
all H24 witnesses; no second election or independent spectral surrogate.
The original three-name gate and all first failures are preserved.
H32 is handled separately; the unrestricted main theorem remains open.
