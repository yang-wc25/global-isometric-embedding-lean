# Verification of the same-root physical window

The ninth group contains exactly two public theorems in two production
sources and one independent check. H14 identifies the central actual ratio
germ and derivative; H15 constructs a common closed time bracket for the
same continued root and Hessian at nearby parameters. The joint physical
X/F producer, original opening and unrestricted Theorem 1 remain upstream.

## Actual complete gate

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.064 s |
| lake-explicit | 0 | 9.424 s |
| lake-default | 0 | 1.922 s |
| strict-axioms | 0 | 2.024 s |

All commands used the pinned Lean4.35.0 and package versions under the
shared compiler lock. The explicit target is PhysicalRootWindowChecks.
Strict Lean was a fresh process with -j1 -DwarningAsError=true; legacy Lake
advice remains visible in the full logs. Default target defines the main
theorem proposition and its successful build does not prove that theorem.

## Immutable checked sources

| Source | SHA-256 before and after |
|---|---|
| PhysicalRootSlice.lean | `f7e1be66f3adad3b6113dda4ade4f298567a24b8f2652ac5fb4aba6c8c06369b` |
| PhysicalRootWindow.lean | `6175d0a2ed2f927b098fd1c384cdc7d8662ebf2f8a13560c96ecde100abb1882` |
| PhysicalRootWindowChecks.lean | `c44d4b274c8fb34a87c2d432c700c9c9951a1162e7c93e5257e49c333161e600` |

All three hashes matched before and after. The two exact names each occur
once in the complete signature queries and once in the transitive axiom
reports. There are no missing or extra names and no nonstandard axioms.
The axiom union is propext, Classical.choice, Quot.sound. Independent review
is PHYSICAL_ROOT_WINDOW_AUDIT.md, SHA-256
`eb56d487841a9505b032bce728c8ad4c233b02c93018c68017f2bd7b98785794`.
The full result SHA-256 is
`2354a2e76e8df95a6451d7c5cd204807f598988b87bc14b8e91ca31b4f41de26`;
the strict raw log is
`9295693102a7f7443303e12f0a330f4d1c0734dbc3f4497ee6ed15dd231154fa`.
Full raw output: logs/20261205T194525.190212Z-physical-root-window-prepublication/.

H15's two actual failed strict attempts are retained. They concerned inner
composition type inference and endpoint rewriting; neither inputs nor
conclusions were weakened. H14 passed its first actual strict invocation.
H16, H17, the complete frame certificate and smooth time consumer each
retain separate proof, build and publication scopes.

Run verify_physical_root_window.py with --toolchain-bin when needed. CAS,
complete readback and the downloaded empty-build verification are recorded
only after those actions actually finish.

## Actual publication and downloaded rebuild

At `3f9eb1faca0aa9a9734f0cdad00ed13659d7f339`, all32 published files
were fully read back, with exact contents, Git blobs and path comparison.
The independent downloaded snapshot had no initial build outputs and
returned versions0, explicit Lake0 (100.161 s), default Lake0 (5.833 s)
and fresh strict0 (2.020 s). The same three source hashes and exact two
signature/axiom queries matched; no nonstandard axiom occurred. Full raw
output and ninth-publication-readback.json are retained. The post result
SHA-256 is `913aedcba251c6e638d6729fb976f1943e53d00adaa1c3fb2ed7bddf638fe6d9`.
