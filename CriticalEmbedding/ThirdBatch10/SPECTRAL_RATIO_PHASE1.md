# N01.C2: the actual scalar spectral ratio and its slice law

## Original claim and phase-one boundary

Issue #1 comment 7464546208 extends the original TB10.N01 claim 7460598164 with one anonymous consumer at `CriticalEmbedding/ThirdBatch10/SpectralRatioMeasureCheck.lean`. It adds no public name. Its map uses the existing `CriticalEmbedding.NewBatch06.spectralRatio` directly. It neither redefines this object nor reproves the N01 measure theorem. This consumer depends on the already accepted N01, not on the still unaccepted N02 producer.

The complete preclaim reading used main `320affb4cd9c4e282a0b8b8d834c79b1b1675d2d`, root `2e7e32b179ea73f1b83de95cd6888a089ea5236c`, CriticalEmbedding tree `bfd2eacc28392b9f506e670c101af221349f7491`, and own tree `0e267bd246a4a9b7f4734de3a89c3ba3e80f7979`. The root and CriticalEmbedding listings were complete, with 13 and 30 entries, and the own subtree had 125 files. Existing controls, pins and B06 sources were unchanged; no applicable AGENTS.md or claims directory was present. Root had fully read 835 Issue comments through 7464487754 before registration, including recovered concurrent insertions. The claim was then fetched individually and its entire body matched. The older role reviews preserve their own earlier search counts and preclaim wording as historical evidence; they are not current claim-state assertions.

Publication must refresh main, compare the current controls and own subtree, use that actual sole parent with expected_sha and force=false, and preserve every foreign sibling. The preparation SHA above is not claimed as the eventual publication parent.

This packet contains no C2 proof body. The proposed canonical Lean path is absent. Root and the original independent reviewer must each read the complete packet at its actual published commit before implementation begins. The same `subgraph.json` gains a root-level N01 anonymous consumer with six small nodes; its existing N1–N7 and entire N02 extension remain unchanged. Public dag.json stays unfrozen and Theorem 1 remains OPEN.

## Exact anonymous interface

The text below is exactly `interfaces/N01SpectralRatio.lean.txt`: 878 UTF-8 bytes, Git blob `ce6bdb92464868decf6198dd75ea8912c8731953`, SHA-256 `99ac2b72b452dc8dc5749533d03660ddc91ba5e4553f57328a274fc4b2bcb5e5`.

```lean
import CriticalEmbedding.ThirdBatch10.SubmersionSlicing
import CriticalEmbedding.NewBatch06.SpectralRatio

open MeasureTheory Set
open scoped ENNReal

namespace CriticalEmbedding.ThirdBatch10

example {Y : Type*} [MeasurableSpace Y] (μ : MeasureTheory.Measure Y)
    {B : Set Y} (hB : MeasurableSet B) {lo hi α U : ℝ}
    (hα : 0 < α) (hU : 0 ≤ U) (u : Y × ℝ → ℝ) (hu : Measurable u)
    (hbound : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi, |u (y, t)| ≤ U)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      α ≤ |deriv (fun s : ℝ => u (y, s)) t|) :
    MeasureTheory.Measure.map
        (fun z : Y × ℝ => CriticalEmbedding.NewBatch06.spectralRatio (u z) 4)
        ((μ.prod MeasureTheory.volume).restrict (B ×ˢ Set.Icc lo hi)) ≤
      (μ B * (ENNReal.ofReal (α / (1 + U) ^ 3))⁻¹) • MeasureTheory.volume

end CriticalEmbedding.ThirdBatch10
```

## Six-node dependency graph

| Node | Direct dependencies | Required internal result |
| --- | --- | --- |
| C1 | B06.spectralRatio_eq_square with parameter 4; sqrt 4 = 2 | The same existing function is R(v)=((v+sqrt(v squared+4))/2) squared and is continuous on the whole real line. |
| C2 | C1; B06.spectral_gap; Mathlib.HasDerivAt.sqrt and arithmetic chain rules | With s=sqrt(v squared+4), beta=(v+s)/2, the actual HasDerivAt result has positive slope 2 beta squared / s. |
| C3 | C2; the bound abs v <= U; nonnegative U | The same slope is at least 1/(1+U) cubed on the whole indicated range. |
| C4 | C2, C3; positive alpha; the given actual slice derivative; differentiableAt_of_deriv_ne_zero and HasDerivAt.comp | The literal composed slice has absolute derivative at least alpha/(1+U) cubed at every point of the closed Icc. |
| C5 | C1, C4; N01.N6 | The exact map in the interface, on the same restricted product measure, has the stated measure domination. |
| C6 | C5; exact body replay, complete type and axiom queries; actual targeted/strict/default native commands | Verified consumer with unchanged head and only standard Lean axioms; failures retained before any repair. |

The crucial quantitative calculation uses the sharper estimate s <= abs v + 2 <= U+2. Together with -v <= U it gives s-v <= 2(1+U). Since (s-v)(s+v)=4, beta=2/(s-v) is at least 1/(1+U). Separately, s <= U+2 <= 2(1+U) gives 2/s >= 1/(1+U). Multiplying the bound for 2/s by the square of the bound for beta gives the cubic slope floor. Merely using the latter, coarser bound on s is insufficient to justify the beta estimate. At U=v=0 the slope and the bound are both exactly 1.

C4 must establish actual differentiability of u on each relevant slice: its positive absolute deriv floor excludes the totalized zero value at nondifferentiable points. The chain rule then applies to the genuine ambient derivative. No C1 assumption is silently inserted. C5 must actually call `map_restrict_prod_Icc_le_of_abs_deriv_ge` with the same mu, B, lo, hi and composed function. It cannot replace the required calculation with a new hypothesis on the final ratio.

## Exact reuse and boundaries

B06 `SpectralRatio.lean` was fetched in full at main `5dbe31fd39682adbf37ac63462b4b302421a42c8`: 6197 bytes, Git blob `3b50d716d522684150ce03b75f94220609168e6b`. Its line 28 defines the signed-root quotient, line 76 gives the positive-determinant square identity, and line 117 gives the normalized scalar identity. Existing zero-crossing and local-continuity statements do not provide this explicit uniform slope price over the given bounded scalar range. The existing T8-B/J1 interfaces receive a floor for the final ratio, and T8-E transports the actual oriented frame. Their ownership is retained.

N01 is the accepted theorem published at `0c08d07afe618e7f0112f546e8eca9f77c6ccef5`, with its actual source, full-type, private consumer and standard-axiom records already archived. Its source remains exactly 4485 bytes, Git blob `3cd89cfff3484a29c8370215d146bf67856eca7f`. Existing Lake configuration and all ten dependency pins stay unchanged. The C2 head has exactly two project imports; no new external dependency or alternate local-embedding, parallelization, manifold or measure library is added.

The transverse measure is arbitrary and may have infinite mass on B. No SFinite, IsFiniteMeasure, topology on Y, continuity of u outside its slices, or interval-order assumption is introduced. Empty, reversed and singleton intervals are retained. Positivity and bounds are needed only at points of B times Icc; measurability of the original u is global. In the U=0, nonempty-interior case with a nonempty B, the input bounds cannot both hold, which does not require an extra exclusion in the theorem.

For the fixed manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1952–1957 identify the normalized physical variable 2 Im(T12)/sqrt(det T). Its positive denominator, actual spectral identity, same branch/root and angular chart, full-window scalar floor, and actual source density remain obligations of their original producers. If a physical ratio equals this composition only on the closed sampling box, one can transfer its pushforward through almost-everywhere equality for the restricted measure. That box equality alone does not transport ambient derivatives at endpoints; a genuine germ identity would be needed for that separate claim.

The distinct quantitative Schwartz proposal in comment 7463918262 remains pending explicit release by original window #8. This increment neither claims it nor interprets ThirdBatch08's nonownership reply as permission. Actual physical carrier selection, Gaussian/Hermite transport, chart derivatives and inverse construction remain with their current owners.

## Evidence state and verification

The dated preflight records the single existing N02 native request and rehashes all 26 frozen inputs. No second queue or edit of those inputs is introduced. N02's actual first target failure and minimal repair remain archived without being relabeled as a pass. J6d and J6e have candidate bodies and independent replay files, but no completed native gate; they are excluded from that current request. C2 likewise has no native result at this phase-one publication.

The read-only native-input review distinguishes the six B07 sources actually required by N01 from the eight B07 files frozen in the existing request. N01 itself and the single B06 source are also needed. A standalone C2 check requires those eight upstream project sources plus source/head/query, before its configuration and default-entry inputs. Adding C2 to the already proposed 33-input J6d/J6e set would add five paths, giving 38. This is a future plan, not a new frozen spec or execution. Static cache inspection found the two missing Mathlib roots Sqrt and Deriv.Inv; the actual same-lock cache state must be rechecked when that later operation is prepared.

The implementation will retain the exact 878-byte head after deleting only its proof insertion. Its independent query must replay precisely the actual anonymous body under a private temporary name and check the complete polymorphic type and all transitive axioms. Targeted Lake, a fresh strict Lean process and that query must actually execute. Any inherited warnings and every unsuccessful attempt are preserved with their real scope and exit. The default Lake entry imports only Foundations.Target, so its success is not proof of the manuscript's Theorem 1 or every unimported module.

Both completed readbacks of the preceding J6e phase-one publication `06f0899858c6ca963db590e536507b299bcbda48` are included verbatim. Root's 11822-byte receipt and the independent 5118-byte receipt establish the earlier 16-file, 96196-byte gate; they do not certify this later C2 packet or any later body. All earlier manifests remain byte-identical historical inventories. SPECTRAL_RATIO_PHASE1_MANIFEST.json lists only this increment.

Work continues with the original three direct roles, with no descendants, parallel native queue, branch, forced push, timer or automated wake-up. No other team's process or path is modified.
