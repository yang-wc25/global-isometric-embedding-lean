# The actual Gram-unit host and its intrinsic measure

The scope has one production source, GramHost.lean, and two exact public
declarations, recorded in Exports.json. All.lean and Checks.lean contain
only these two exports. The global prescribed-metric theorem remains open.

## Executed source and independent checks

The final author source SHA256 is
`d3f34d5a0f477f5c558b9ef386d6e30b6440059a07b7b02e462e12660838d43d`.
Its third strict source run exited 0 with no diagnostics, and the exact
two-name query exited 0 with only propext, Classical.choice and Quot.sound.
The final author receipt is Logs/production/third-receipt.json, SHA256
`602a5a20ee8989451ef8b5a20b92c8bede971deb21d271ef05186c418825f2be`.
The two preceding failures were an unavailable multiplication-monotonicity
alias and an extra argument to zero_le. The final proof uses the pinned
library's actual lemma; its mathematical statement was unchanged. Both
failures and all original query/source logs are preserved in Logs/production/.

Independent fresh compilation of the source and its separate exact two-name
query completed in 9.940 seconds, both exit 0. The four raw files are in
Logs/independent/; the query SHA256 is
`faea5567caeeac096b9cff8f462f951dcd450cc882d4f8467bb2d2cec563f290`.
The independent receipt SHA256 is
`a555baa7a4200f4608f3f8bca73396965fbdbe57b57e201da330ec947dffd1cf`.
The five published B07 source/object pairs and the actual AH14 source/object
inputs were checked directly and their records are retained in this scope.

## Canonical gates actually executed

| Gate | Result | Elapsed seconds | Raw SHA256 |
|---|---|---:|---|
| Explicit All and Checks | exit 0; 2965 jobs | 24.200173 | `1f9a02906e9f9ce84c30f8ab6a37604a27bf3dd391b5e4c758357b1003adda03` |
| Default lake build | exit 0; 2608 jobs | 1.541934 | `150602ae73b55fd9b25eb260c3550c8c1cb9500e5d4d6452bd6ac34638ac6a9d` |
| Fresh strict two-name query | exit 0; both exact queries | 2.647896 | `a374817aed4dab9584feee18d04b461d621c8c5533797349739f8e7cd7d6dab8` |

The actual receipt is ../Logs/lake-unit-measure-01/receipt.json, SHA256
`9dc618d5cb461f7b5a201b835a01c32e96d918d0fd5f81734fd422f06008d344`.
All 83 recorded source/configuration inputs were unchanged. The aggregate
and fresh queries each contain both exact names with only the three standard
axioms. No future or failed command is counted in these figures.

## Exact geometric and measure contract

For the same actual Gram-normalized map nu and its guarded left inverse,
Pnu is the pushforward of model Haar restricted to K. M is Hausdorff
measure of dimension finrank Z, restricted to the actual compact image
nu(K). Both positive finite comparison constants are selected before any
quadratic or sublevel threshold. The proof directly consumes B07's
published compact-immersion comparison.

The original Q sublevel is closed and measurable. A genuine map/restriction
identity identifies Pnu's value with the original model sublevel. Thus
M's bound keeps the same exponent and cutoff and multiplies the coefficient
by its comparison constant. No global measurability of a chart outside
the supplied guard is assumed.

The concrete mixed-stress statement consumes AH14 once and retains the
same H, ambient inverse, source point, positive-radius closed ball and
raw finite jet menu. Its intrinsic dimension is the full model dimension,
not the number of free coordinates d. This is neither an ambient top-degree
measure nor an identification with the paper's physical probability law.
Material-uniform comparison constants, radial densities and independence
of two labels are separate obligations.

GramFamily, FamilySublevel and ReferenceFamily are excluded from this scope.
