# Verification of the supported normal displacement

The SP compiler run at base `f0f965ac118b79ad2f1ed8d42d93ccee5dee058b`
completed all 3,777 Lake jobs in 9.21 seconds. Five fresh
warnings-as-errors Lean processes then passed. The independent
consumer checked ten production signatures and issued sixteen axiom
queries covering those ten declarations, two independent regressions
and four reused results. Every query in the fresh consumer log matches
its declaration and source line in the Lake log, and each lists exactly
`propext`, `Classical.choice` and `Quot.sound`.
[Successful receipt](../Logs/supported-second/receipts.json) ·
[Lake output](../Logs/supported-second/lake.log) ·
[Fresh consumer output](../Logs/supported-second/strict-SupportedNormalChecks.log).

## Commands and outputs

The dependency build ran
`lake build CriticalEmbedding.NewBatch09.Normal.SupportedNormalChecks CriticalEmbedding`.
Each strict process compiled the indicated source with
`-DwarningAsError=true`. The four producer-only processes completed
with empty output.

| Process | Seconds | Exit code | Raw SHA-256 |
|---|---:|---:|---|
| Lake | 9.21 | 0 | `db398df9162034f8c5ba4c83348379409e1fce86b12e8c6b8c61fc34cee190df` |
| SupportedNormalField | 3.91 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| SupportedNormalRegularity | 3.69 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| SupportedNormalStrain | 7.73 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| SupportedNormalJets | 3.06 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| SupportedNormalChecks | 2.93 | 0 | `8ba583b7958ba07fb32a488ba5d0cb441e0ad708bc5c2eea3b3ed0e46ec95bca` |

| Final source | SHA-256 |
|---|---|
| SupportedNormalField | `46ec4b4b0df81892e44bb2c9d89d24bddf7fc548e01c33f5a4600040a7a39eef` |
| SupportedNormalRegularity | `6b00d445b50e36ee6577665db62535c2cd812354b34d1285183b08ae0c231b18` |
| SupportedNormalStrain | `d50e39b756b27bca44dbc48bf55c399231e32f723bac3945a281b52c0e5e5db0` |
| SupportedNormalJets | `ef2dc516becacd570cb030bffcda6e7be2fb4e0eccaeeba91bf8bdf7d017e3bf` |
| SupportedNormalChecks | `1791419d66aa1d3f4354b6a69b124dbdef84ceea6dd5d4d416c3c44b8bfc40f7` |

## The first attempt and the independent replay

At base `c3d6c9fa51784459d99e52f9c9dc6fd025bea538`, the first Lake
process exited one in 21.25 seconds. The derivative-support theorem
accepts the scalar field as an implicit parameter. Passing ℝ in the
position reserved for the natural derivative grade left the position-jet
module uncompiled. The corrected call supplies `(𝕜 := ℝ)` by name.
The five original sources and the actual runner are archived alongside
the failure. The failed raw Lake output has SHA-256
`d3cdfb74c6a84183e3788bb9941b4d905dbba3df9e42abdaafcab864606f2800`.
[Original snapshots](../Logs/supported-first/source-snapshots.json) ·
[First Lake output](../Logs/supported-first/lake.log).

The independent validator checked both archived runners and all ten
source snapshots. Only `SupportedNormalJets` changed on retry. It
verified the six final process exits, their raw SHA-256 digests, the
absence of Lean placeholders or custom axioms in the five final sources,
and the exact types and axiom results above. The root coordinator also
replayed the validator successfully. The final process receipt has SHA-256
`811c19a2206fc445dfc5c8d548a23185748b67a4d1d872d315225f45280d4206`,
and the independent audit has SHA-256
`a58f79360f62c1109969fbce8e03a55cd2f0fb1a1d29eb50e369f82bca492597`.
[Validator](validate_supported_normal.py) · [Audit](../Logs/supported-audit.json) ·
[Per-declaration source scan](../Logs/supported-source-scan.json).

## Mathematical scope

The same canonical finite displacement `N=∑ᵢ cᵢUᵢ` is used at every
step. Its coefficients vanish at zero forcing even if the local
entry map is singular. Consequently `tsupport N ⊆ tsupport W`, and
compact support transfers from the forcing. When `tsupport W ⊆ O`
for the open material window, local regularity supplies global
Euclidean regularity. Local normality and the genuine image condition
supply the full normalized strain `−W` everywhere. At exterior points
`N` vanishes on an entire neighborhood, so its differential vanishes.

The original position table on `O` transfers to all Euclidean points
at the same grade, width and nonnegative price, including for an empty
window. Cross-chart compatibility, production of the geometric image
and reserve, a position table constructed from frame and coefficient
data, the quadratic metric update and the global embedding theorem
remain separate mathematical obligations. The closed-support and
cutoff examples document the precise hypotheses used here.
[Mathematical audit](../SUPPORTED_NORMAL_AUDIT.md).
