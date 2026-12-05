# Build report for the full ordered tensor entry norm

At main `f79769193c5c463d05a70005abec69f3177dd229`, Lake completed 3,780 jobs. It built `CriticalEmbedding.NewBatch09.Normal.EntryNormChecks` and `CriticalEmbedding` in 20.77 seconds. All five subsequent Lean 4.35.0 source checks passed with `-j 1 -DwarningAsError=true`. The six processes used the same five source hashes throughout. [Successful receipt](../Logs/entry-norm-third/receipts.json) · [Independent audit](../ENTRY_NORM_AUDIT.md)

## Verified mathematical scope

For every natural dimension `n`, the source of `bilinearEntries n` carries the original curried continuous-linear-map operator norm. The target carries the Euclidean norm on all ordered pairs of `Fin n × Fin n`. The squared target norm is the sum of squared strong-dual norms of the rows. The two norms satisfy `‖T‖ ≤ ‖bilinearEntries n T‖ ≤ √n * ‖T‖`, and the reading operator itself has norm `√n`. The real inner product attains the upper estimate. This proof applies also to the empty basis. [Norm comparison](../Normal/BilinearEntryNorms.lean) · [Sharp norm](../Normal/BilinearEntryLower.lean)

Composing a full-form synthesis with the reading operator sends the existing class `firstJets B a` to `firstJets (√n * B) a`. The coefficient theorem uses the actual positive lower bound of `normalRowSynthesis` and the weighted tables of the actual rows and forcing. The zeroth derivative bound supplies the entry operator’s upper bound. The resulting half-Gram coefficient is smooth on the open set and satisfies the displayed finite-grade estimate. Constructing the geometric lower bound and the input tables for the prescribed-metric iteration remains upstream. [Class transfer](../Normal/ShapeEntryReserve.lean) · [Coefficient theorem](../Normal/ShapeFloorCoefficients.lean)

The three anonymous checks verify that `‖bilinearEntries 0‖ = 0`, that the nonsymmetric rank-one form `T(v,w) = v₀ w₁` gives entries `1` at `(0,1)` and `0` at `(1,0)`, and that class transport applies to the exact map `normalRowEntryMap μ F U x` with the same fields, point and floor. [Independent consumers](../Normal/EntryNormChecks.lean)

## Successful commands and frozen sources

All start times below are UTC on 2026-12-05. The four strict producer processes exited zero with empty combined stdout and stderr. The strict consumer printed the six types and ten kernel axiom reports. The archived command arguments and elapsed times are recorded for each process. [Command receipt](../Logs/entry-norm-third/receipts.json)

| Process | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---:|---:|---|
| [lake](../Logs/entry-norm-third/lake.log) | 21:04:23.491 | 20.77 | 0 | `d4e939f3dd9e9627d02ffee52665c7c243ed42e01e60ae81937258c1ec3657d7` |
| [strict-BilinearEntryNorms](../Logs/entry-norm-third/strict-BilinearEntryNorms.log) | 21:04:53.316 | 3.08 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-BilinearEntryLower](../Logs/entry-norm-third/strict-BilinearEntryLower.log) | 21:04:56.395 | 4.46 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-ShapeEntryReserve](../Logs/entry-norm-third/strict-ShapeEntryReserve.log) | 21:05:00.861 | 3.55 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-ShapeFloorCoefficients](../Logs/entry-norm-third/strict-ShapeFloorCoefficients.log) | 21:05:04.412 | 4.02 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-EntryNormChecks](../Logs/entry-norm-third/strict-EntryNormChecks.log) | 21:05:08.430 | 4.02 | 0 | `2a82c256c70407ab9561eec2a876c5a4c44c27d3bfb6165abed11509f9944387` |

| Lean source | SHA-256 in the successful run |
|---|---|
| [BilinearEntryNorms.lean](../Normal/BilinearEntryNorms.lean) | `1f6a5ee5d518739f06138a25876235b3253b5478328e4bb37d6e16a10e0b9ec5` |
| [BilinearEntryLower.lean](../Normal/BilinearEntryLower.lean) | `d69a203d62a54650d81fcd3790084c082b7b19e13f8ee66de999c012060d566a` |
| [ShapeEntryReserve.lean](../Normal/ShapeEntryReserve.lean) | `1e029b5a3017ca036501e897385c48ba9ea5664db56a25a54741b6f313b4a4dc` |
| [ShapeFloorCoefficients.lean](../Normal/ShapeFloorCoefficients.lean) | `d89ee15b97035124349003a6ca1c7eb4760a9536ea3975f74d6b6ed484a5cfc6` |
| [EntryNormChecks.lean](../Normal/EntryNormChecks.lean) | `08acb245704a0af279605a88babb0b9dc0144d94558b41e89f393bae35451964` |

Each archived source matches its recorded hash. The final five also match the working sources. The successful receipt has SHA-256 `13ff72cfde50653a5071b68c02e2a909a1f2a9f0af4db15f69aa6d544f9f7716`. The source snapshot manifest has SHA-256 `b87da3228b1f29a159531caf72bc41ab58332b1fa358f14c1935d1bb1a33eef9`. [Source snapshots](../Logs/entry-norm-third/source-snapshots.json)

## Failed attempts and IR verification

Both earlier attempts ran at main `7170a6bf73ce656de91a95354f95de7cc25feb16`.

| Attempt | Start UTC | Seconds | Exit | Raw log SHA-256 | Receipt SHA-256 |
|---|---|---:|---:|---|---|
| [First Lake run](../Logs/entry-norm-first/lake.log) | 20:51:11.920 | 12.04 | 1 | `511244e0ea0b7534148a34831a4c5da19b86d77c04865e6743cb6c9e6e482f3c` | `ffa43b43eb7e9b6abd935a051d6f107817f02deb7854c29da5c3d8c62e063e04` |
| [Second Lake run](../Logs/entry-norm-second/lake.log) | 20:54:25.249 | 5.77 | 1 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | `a58feb89f64fadc770d09b14d8add2295120c272b250a6e1eac4d46d7430e423` |

The first Lake run reported a type mismatch at `BilinearEntryLower.lean:66:81`. It required `‖T‖ ≤ 1` and received the scalar-field-parameterized theorem `norm_innerSL_le`. Supplying `ℝ` explicitly changed that one source from `06418fa6c3c1c2955791a6cc7027d3f08746ef5e1639ef1b0bf850ea437a544c` to the successful hash above. The other four source hashes matched across all three attempts. [First receipt](../Logs/entry-norm-first/receipts.json) · [Original source snapshots](../Logs/entry-norm-first/source-snapshots.json)

The second Lake process exited one and emitted zero bytes. Its internal failure cause remains unknown. A subsequent `mkdir` for the attempt’s source snapshot raised `OSError 28` (`ENOSPC`). The coordinator later archived the five inputs against their pre-run hashes. [Second receipt](../Logs/entry-norm-second/receipts.json) · [Second source snapshots](../Logs/entry-norm-second/source-snapshots.json)

Under the shared build lock, the coordinator moved this workspace’s regenerable Lake IR directory to `/tmp/b09-844f8053dda8-lean-ir` and retained a symbolic link at the original location. All 421 inventoried files, totaling 312,975,775 bytes, matched their SHA-256 digests before and after the move. A further read-only check for this report verified all 421 sizes and hashes at the destination and the link target. The relocation inventory has SHA-256 `edc86266412fc18ef2fc1b158f7150f87ab05212a691a86699c2e4d7708e74af`. [IR relocation inventory](../Logs/entry-norm-cache-relocation.json)

The second and third attempts used byte-identical Lean sources and runner. Across all three attempts the archived official runner has SHA-256 `be0379d502a52d2d8a31ba2b24d1555c79f3b8d92a28bc80398764bbb0f073da`. [Second runner](../Logs/entry-norm-second/runner.py) · [Successful runner](../Logs/entry-norm-third/runner.py) · [Independent comparison](../Logs/entry-norm-audit.json)

## Complete signatures and axiom reports

The successful strict consumer printed the following six producer types and ten distinct axiom reports. Each report lists exactly `propext`, `Classical.choice` and `Quot.sound`. The independent scan also matched the corresponding Lake output and the three anonymous consumer proofs. [Raw consumer output](../Logs/entry-norm-third/strict-EntryNormChecks.log) · [Source and query scan](../Logs/entry-norm-source-scan.json) · [Validator](validate_entry_norm.py)

```text
norm_bilinearEntries_sq : ∀ (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ),
  ‖(bilinearEntries n) T‖ ^ 2 = ∑ i, ‖T (EuclideanSpace.single i 1)‖ ^ 2
norm_bilinearEntries_le : ∀ (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ), ‖(bilinearEntries n) T‖ ≤ √↑n * ‖T‖
norm_le_bilinearEntries : ∀ (n : ℕ) (T : E n →L[ℝ] E n →L[ℝ] ℝ), ‖T‖ ≤ ‖(bilinearEntries n) T‖
norm_bilinearEntries : ∀ (n : ℕ), ‖bilinearEntries n‖ = √↑n
@bilinearEntries_comp_mem_firstJets : ∀ {D : Type u_1} [inst : NormedAddCommGroup D] [inst_1 : NormedSpace ℝ D] (n : ℕ)
  (S : D →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) (B a : ℝ),
  S ∈ FirstJetClass.firstJets B a → bilinearEntries n ∘SL S ∈ FirstJetClass.firstJets (√↑n * B) a
@inImageNormalCoefficient_weightedJetBound_of_shape_floor : ∀ {n p q : ℕ} (μ : ℝ) (F : E n → E p)
  (U : Fin q → E n → E p) (W : E n → E n →L[ℝ] E n →L[ℝ] ℝ) {O : Set (E n)},
  IsOpen O →
    ∀ (J : ℕ) (δ : { r // 0 < r }) (a T : ℝ) (R : Fin q → ℝ),
      0 < a →
        (∀ (i : Fin q), ContDiffOn ℝ (↑⊤) (normalizedNormalShapeRow μ F (U i)) O) →
          ContDiffOn ℝ (↑⊤) W O →
            (∀ x ∈ O, ∀ (e : E q), a * ‖e‖ ≤ ‖(normalRowSynthesis μ F U x) e‖) →
              (∀ (i : Fin q), WeightedJetBound J δ O (normalizedNormalShapeRow μ F (U i)) (R i)) →
                WeightedJetBound J δ O W T →
                  ContDiffOn ℝ (↑⊤) (inImageNormalCoefficient μ F U W) O ∧
                    WeightedJetBound J δ O (inImageNormalCoefficient μ F U W)
                      (halfCoefficientJetBudget J a (√↑n * ∑ i, R i) (√↑n * T))
'OrthonormalBasis.norm_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'innerSL_apply_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.Installation.FirstJetClass.firstJets' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.NewBatch09.inImageNormalCoefficient_weightedJetBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CriticalEmbedding.NewBatch09.norm_bilinearEntries_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.NewBatch09.norm_bilinearEntries_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.NewBatch09.norm_le_bilinearEntries' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.NewBatch09.norm_bilinearEntries' depends on axioms: [propext, Classical.choice, Quot.sound]
'CriticalEmbedding.NewBatch09.bilinearEntries_comp_mem_firstJets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CriticalEmbedding.NewBatch09.inImageNormalCoefficient_weightedJetBound_of_shape_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
