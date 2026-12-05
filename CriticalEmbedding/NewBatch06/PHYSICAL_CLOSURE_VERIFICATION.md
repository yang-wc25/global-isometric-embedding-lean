# Same-source verification of certificates, smooth time and physical divisors

This twelfth publication candidate contains seven new public theorems and
one owned proof-prefix refactor, checked together with its two unchanged
existing callers. The full release checks ten declarations in eight
production sources plus one independent check source. The four earlier
individual verification scopes remain recorded with their raw failures and
successful gates. Combining them here verifies the same source versions
through the actual E1 refactor and the downstream smooth-time/divisor chain.
It does not change any mathematical statement or broaden a success claim.

## Actual combined gate

| Command | Exit | Elapsed |
|---|---:|---:|
| versions | 0 | 0.065 s |
| lake-explicit | 0 | 4.335 s |
| lake-default | 0 | 1.877 s |
| strict-axioms | 0 | 2.328 s |

The explicit target is PhysicalClosureChecks; default Lake also actually ran.
The fresh strict Lean command uses -j1 -DwarningAsError=true. Nine source
hashes stayed unchanged. The exact ten full signatures and ten transitive
axiom queries match the expected names with no omissions or extra names.
Only propext, Classical.choice and Quot.sound occur. Independent audit:
PHYSICAL_CLOSURE_AUDIT.md, SHA-256
`2e7c7dc2c6415ee0f8c84ed56af5e6bafa0a82822fa7b2ab13d4e2ea80e1ff55`.
Full raw output is logs/20261205T203718.399970Z-physical-closure-prepublication/.
Result SHA-256:
`72f540e3f52b6bbe59c8bffb4d5510c7ad22bf62cb22422cbe9231f011e4d47c`.
Strict raw output SHA-256:
`426d1f6f9bd8e6e271d76e623d276d3cc6856a753d3e921bf278eea5ea15ce7f`.

## Mathematical scope and original assumptions

H18/H19 preserve the complete same-frame crossing certificate and one actual
right sign. The E1 public declaration is byte-for-byte unchanged (1472
bytes), as is its proof suffix (1220 bytes). E2 and H6 are unchanged files.
The saved old source is retained, and the combined verifier checks these
contracts before and after its commands.

H20/H21 produce one smooth hitting time by the original implicit API and
retain the same physical root, Hessian, target, time window and spectral
reserves. The explicit CompleteSpace P assumption belongs to this smooth
implicit-function API. It is not silently inserted into an earlier theorem.
The uniform small-divisor conclusions apply only at that chosen time.

H22 uses Mathlib Liouville for the already established irrational integer
quadratic root; irrationality alone is not treated as a quantitative bound.
For fixed q one positive epsilon precedes all parameters and occupations.
H23 consumes the original shiftedCurlFloor theorem, and H24 specializes it
to the same actual weighted signed values and the same smooth time. The
numerator c*epsilon is common; the lower bound still has denominator(a+1)^2.
No uniform constant over all rational q or every continuous time is asserted.

The actual opening, same-frame physical family construction and geometric
identification remain upstream. H25/H26/H27 are separately registered
consumers and are excluded from this release. The default root target
still defines PrescribedMetricTarget without supplying its embedding
witness. The unrestricted Theorem1 remains unproved here.

## Preserved evidence and publication boundary

Each original source attempt is retained, including the first H20 failure.
The unchanged E1 statement and full historical body stay in
logs/history/e1-complete-certificate-refactor/. The four individual audits
and verification reports specify their exact five/two/two/one-name scopes.
The combined release does not relabel those historical results.

The eleventh commit's actual downloaded successful verification is archived
in eleventh-publication-readback.json and its five raw log files. Only its
completed regenerable build outputs were removed after archiving and byte
comparison. Earlier snapshots are losslessly archived with per-file hashes.
This candidate's CAS, complete readback and downloaded build will be recorded
only when executed. No branch or force update is used.
