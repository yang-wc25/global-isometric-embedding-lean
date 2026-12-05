# Actual-host consumer packet: executed validation

The third B01 packet contains seven production sources and twelve exact public
declarations, listed with source hashes in `Exports.json`. It depends on the
published continuation commit `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a` and the
unchanged Lean 4.35.0 / pinned Mathlib and globalEmbedding environment. Later
`HostRefinements/` sources are excluded from this packet.

## Actual source and kernel checks

Every production source has a successful strict compilation matching its final
hash. The twelve declarations have actual `#check @` and `#print axioms` output,
and each closure consists exactly of `propext`, `Classical.choice`, `Quot.sound`.

* AH1/2 preserve the original homogeneous and mixed-stress pencil readings.
  Their strict producer logs and both public queries are in `Logs/`.
* AH3 reuses the published B07 `ParametricWitness` and produces a genuine unit
  direction menu on the actual nontrivial model. The independent run rebuilt
  both this source and the pinned B07 input, then also queried the same-byte
  AH1/2 producer objects: four distinct declarations, all standard axioms.
  [Independent receipt](Logs/independent/unit-and-projective/receipt.json)
* AH4 constructs an actual ambient left inverse for the concrete pivot and
  submersion chart and proves the corresponding derivative splitting. Its
  three producer queries and all strict attempts are archived.
  [Producer receipt](Logs/independent/immersion-production/second-receipt.json)
* AH5/6/7 have strict results for the original quadratic coefficient sphere,
  the same square-pencil host, and a supplied smooth material host family.
  The five exact producer queries used only standard axioms. The first AH5
  elaboration failure is retained as a failed attempt.
  [Source and object receipt](Logs/sublevel-guards-receipt.json)
* The second independent run freshly rebuilt AH4, AH5 and AH7, loaded the
  verified same-byte AH6 object, and queried eight distinct declarations.
  Together with the previous four this is exactly the twelve-name inventory.
  [Independent receipt](Logs/independent/immersion-and-sublevels/receipt.json)
  · [Independent name inventory](Logs/independent/actual-hosts-query-inventory.json)

The B07 uniform sublevel import closure comprises nineteen actual published
sources and twenty-three artifact files. All source SHA-256 and Git blobs
matched the published revision and the successful original producer checks.
An independent reviewer repeated that complete comparison, including the
actual published `UniformAnalyticSublevel` text. Reuse of these artifacts is
separate from fresh source compilation. [Dependency intake](Logs/b07-sublevel-intake.json)

## Aggregate gates

The explicit `ActualHosts.All` and `ActualHosts.Checks` Lake targets returned
zero after 2,931 jobs in 71.857 seconds. The preceding shared-lock wait was
190.684 seconds. The actual kernel output contained all twelve requested names
exactly once, each with the three standard axioms. The raw output SHA-256 is
`5ae3504824213269a7b019955271394c10ef87de32fef8cd187bd61989861851`.
[Executed command and frozen inputs](../Logs/lake-actual-hosts-01/receipt.json)

The default build also returned zero after 2,608 jobs in 2.037 seconds. The
separate strict canonical twelve-name query returned zero in 3.346 seconds,
with every requested name occurring exactly once and only the three standard
axioms. Its raw log SHA-256 is
`8be8938535567a1795ae5737b54a588c555f8fada2b35224bdb5944e4219a3df`.
All sixty-six frozen source/configuration inputs remained identical before
and after every gate. An independent reviewer repeated the complete hash and
name-multiplicity comparison. [Exact closure review](../Logs/lake-actual-hosts-01/exact-axiom-review.json)

The reusable driver is
`Verification/build_continuation.py --namespace CriticalEmbedding.NewBatch01.ActualHosts`;
its default namespace retains the preceding continuation behavior.

## Mathematical scope

The actual square pencil still supplies the specified high node and onto
normal differential as inputs. AH6 constructs its own ordinary-rank chart
and compact ball before the Haar measure or quadratic is chosen. The estimate
uses Haar measure on that coordinate model. It does not identify physical
sampling measure, density, or area on the embedded rank stratum.

AH4's derivative splitting belongs to its explicit chart construction. It
cannot be attached to another anonymously selected chart just from two
separate existential statements. The next refinement scope addresses that
same-witness requirement. AH7 assumes the actual jointly smooth host family,
common compact guard and nonzero angular germs; it does not produce their
persistence from the reference model. The global prescribed-metric theorem
remains open.
