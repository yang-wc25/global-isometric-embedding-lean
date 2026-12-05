# Verification of actual spectral regularity and signed partial floors

The eighth source group contains exactly three public theorems in two
production files and one independent check source. H11 gives arbitrary
real C^n regularity of the actual signed values and their ratio, using the
physical Gram germ. H12/H13 give a prescribed signed slice-derivative
floor near one joint point or uniformly over one compact central guard.
They do not construct the physical joint family or a central speed floor.

## Actual complete gate

All commands used the pinned Lean4.35.0 toolchain and package versions
under the shared compiler lock. The explicit target is
CriticalEmbedding.NewBatch06.SpectralRegularityChecks.

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.066 s |
| lake-explicit | 0 | 10.716 s |
| lake-default | 0 | 2.397 s |
| strict-axioms | 0 | 2.587 s |

The last command was a new Lean process with -j1 -DwarningAsError=true.
The default target still defines the unrestricted theorem's proposition;
a successful default build is not its proof. Legacy Lake advice remains
in the full logs and is not counted as warning-free strict verification.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| PhysicalSpectralSmooth.lean | `4962d05b51acb9896ffdece39597e448dc943bc7dca87230cd0227f20aa9f336` |
| PartialDerivativeFloor.lean | `5ff84fd92e4abf66425d3f15819f82ae9d0a0140c3b6b15d48a3548aeae0908f` |
| SpectralRegularityChecks.lean | `8c7c26c32f96cc67fa7a3f8c9446a91fecf7466351bab78e4a95dae926522064` |

Each of the three exact public names appears once as a full signature and
once in the transitive axiom report. All names match, without missing or
extra queries, and the axiom union is propext, Classical.choice, Quot.sound.
SPECTRAL_REGULARITY_AUDIT.md contains the independent mathematical, source
and output review. Its SHA-256 is
`45c501508d705078e8929ba6a948aa91c7eb85ad76d57a659704121c4d0d8c83`.

The full result is in `logs/20261205T191129.495260Z-spectral-regularity-prepublication/result.json`,
SHA-256 `75abb10bcef6238c0bd54d4adfebab0024a2566f6ad8d5a8cf68965027e7e0b5`.
The raw strict log SHA-256 is
`12000d89533875d639b4496fb5e863b7ec63b85795e16dda388f3ed9062f48d7`.

## Preserved failure and scope limits

H11's first strict invocation failed because ContDiffAt.const_mul was not
an available API. The three terms now use explicitly typed constants and
ContDiffAt.mul. The complete failed and successful logs are both retained.
No statement or hypothesis was changed. H12/H13 passed their first strict
invocation. No regularity of H or its CFC square root is added. The strict
margin in H13 is necessary; a nonstrict old floor cannot generally be
retained unchanged. Empty compact guards and arbitrary real normed
parameter spaces are allowed.

Run verify_spectral_regularity.py to reproduce the complete sequence, with
--toolchain-bin if necessary. The main CAS, complete readback and an actual
downloaded empty-build snapshot are recorded only when they occur. H14,
H15, H16 and the upstream physical-family handoff are outside this exact
three-name proof scope.

## Actual published readback rebuild

The eighth publication at `90cdafb3ad620b7bfffa44d2221b8705de9a9507`
was fully read back:27 exact files and Git blobs. The independent downloaded
snapshot started without build outputs and actually returned versions0,
explicit Lake0 (24.443 s), default Lake0 (5.850 s), and strict0 (2.073 s).
The same three source hashes, three complete signatures and standard-only
axiom reports matched. The immutable result SHA-256 is `71fc419e385d98857611acee606b58414486dcb41f050deb4c40d467a3eb3a81`; full logs and
eighth-publication-readback.json are retained. This closes this group's
publication verification, not the unrestricted main theorem.
