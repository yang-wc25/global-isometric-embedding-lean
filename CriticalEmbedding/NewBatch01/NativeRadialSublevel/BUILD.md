# Prescribed-cometric radial host verification

The single declaration in `Reference.lean` has the exact head registered in
`DAG.md`. The source SHA256 is
`921462b247f1724bfb9564f8135228f6a55bac3aebf3a8dd0b114ce753c7e716` and the
Git blob is `b51462fcc9d3a1578d0265def4c096f47bead41e`.

| Native gate | Exit | Elapsed | File in `Logs/production` |
| --- | --- | --- | --- |
| First source elaboration | 0 | 8.098 s | `first-Reference.log` (empty) |
| Exact signature and axiom query | 0 | 2.010 s | `first-AuditNativeRadial.log` (1789 bytes) |

The source and query used Lean 4.35.0 with `-j1 -DwarningAsError=true`.
The exact query on
`CriticalEmbedding.NewBatch01.exists_reference_family_tangent_cometric_radial_sublevel_guard`
reports `propext`, `Classical.choice` and `Quot.sound`. The author receipt,
source and query snapshots, both logs and the outer runner output are
archived together. The input inventory records the two direct imports,
the reused native cometric theorem and its repaired coefficient dependency.
The author verified identical bytes for both prefixes' overlapping objects.

| Evidence | SHA256 |
| --- | --- |
| Author receipt | `940c3f9da5156bcc4ed2bde4fc3361301ebc8c9568fc0c5527eb9e41e535f44c` |
| Source and object intake | `5073083efb4d14eb8bc3d2adc603d6698be6d6c2632ea44794b022c80d0e96d8` |
| Query source | `f06a3346bec72b9cd06c5fc14b9f4aa55d597e0891dc3f0acc48a5d2903bbbb7` |
| Query output | `42c1d64cd7c76a003d2ed47c92614623360e275529b75528b769cc13cf3640b5` |
| Author object | `b8d4ea64f7baf02567053b4cfbb1c06303339ffcab1d2db0d7dc873c88eee875` |

The verified AH25 author receipt is
`c45fa6de81ed9fa69ad5852380ae84b4e9e75c7b77aee6128a11e8d772b91088`.
The verified AH28 author receipt is
`4523e3336aa1bdecbc100633d4031c618dc2026eaff8634d07d2d96d732469d8`. Its
own input inventory has SHA256
`bc55f1380e8c41bdd04e5638e6121ea57ee40d9248a0f1f0761cde364ffed7ad`.
# Canonical verification

The one-source, one-name canonical entry completed3204 explicit jobs in
18.597499846 seconds. The unchanged default root completed2608 jobs in
5.183862603 seconds; the fresh strict one-name query completed in
3.415799371 seconds. All three actually ran and exited zero with87
unchanged source/control inputs. The permanent Checks entry enables
pp.deepTerms so the long statement is printed without depth ellipses.
[Canonical receipt](../Logs/lake-native-radial-sublevel-01/receipt.json)

The receipt SHA256 is
`724518e0cb2c120c9352743e1a959456f12f634eba14693304aaf8fc0fe67711`.
The explicit raw SHA256 is
`d828b431a5890d0338e33b1b87f110bfe728a4f312e8ae8a8fa0264b5477bcce`.
The fresh query raw SHA256 is
`a7dce4d5340de0dad31d95f5c7e62a7d9b8520a9ce1e0e6ffb0c86c8e041c059`.
Only propext, Classical.choice and Quot.sound occur for the public name.
The independent fresh source and long-query pair also exited zero in
10.566 seconds, with109 sources and108 prerequisites; its receipt SHA256
is `ce1acf9a7302cef4a8845ed54cd24d1e15b1e11f6eb85a924986ab30f1beed44`.
The full source header matches the pre-code DAG, and the same prescribed
metric, chosen family and angular guard are retained throughout.

