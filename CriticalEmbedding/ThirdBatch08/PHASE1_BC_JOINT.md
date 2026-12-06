# Candidate phase one for the dominated shifted-curl check

The candidate proposes one downstream anonymous check at `CriticalEmbedding/ThirdBatch08/DominatedShiftedCurlChecks.lean`. Its registration and phase-one publication may proceed during the existing B/C/D validation after the coordinator inspects fresh main and the issue ledger. Its only imports are the B and C producers. D’s Gaussian and the three existing independent check modules have no mathematical role in this example. The eventual single-target check has a separate validation record.

## Exact file with the proof body omitted

The following UTF-8/LF text has 1,527 bytes and 34 lines including the final newline. Its SHA-256 is `d4ee1e9017e8e0b57d704d395e7877ddb1f178876ddc0b5ddeb12373919d5981` and its Git blob ID is `7d9014694e00362fb178a024f09a59442a15e395`. Local exact bytes are in `meta/bc-dominated-shifted-curl-frozen.txt`. The only anonymous head extends from `example` through the closing parenthesis of the ENNReal bound and has 1,247 bytes with SHA-256 `b81e5dddae818e8f2ba7b0db5ba1811d376cc0d12dd626ccdd65cd848f8408ed`, excluding the newline after the bound. The body insertion point is byte offset 1,490, immediately after that parenthesis. The 37-byte suffix starts with two LF characters and ends in the namespace close and a final LF.

```lean
import CriticalEmbedding.ThirdBatch08.DominatedDiophantine
import CriticalEmbedding.ThirdBatch08.ShiftedCurlEquivalence

open Set MeasureTheory CriticalEmbedding.Correction.Phase1
open scoped ENNReal

namespace CriticalEmbedding.ThirdBatch08

example
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) {B : Set Y}
    (hB : MeasurableSet B) {lo hi c : ℝ} (hc : 0 < c)
    {f : Y × ℝ → ℝ} (hf : Measurable f)
    (hfloor : ∀ y ∈ B, ∀ t ∈ Set.Icc lo hi,
      c ≤ |deriv (fun u : ℝ => f (y, u)) t|)
    (Q : Measure (Y × ℝ)) (M : ℝ≥0∞)
    (hdom : Q ≤ M • (μ.prod volume).restrict (B ×ˢ Set.Icc lo hi))
    (R : ℕ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hrange : ∀ᵐ p ∂Q, f p ∈ Set.Icc (-(R : ℝ)) (R : ℝ))
    (lambdaPlus lambdaMinus : Y × ℝ → ℝ)
    (hplus : ∀ᵐ p ∂Q, 0 ≤ lambdaPlus p)
    (hminus : ∀ᵐ p ∂Q, lambdaMinus p < 0)
    (hguard : ∀ᵐ p ∂Q, ε ≤ lambdaPlus p / |lambdaMinus p|)
    (hratio : ∀ᵐ p ∂Q, lambdaPlus p / |lambdaMinus p| = f p) :
    let curlFail : Set (Y × ℝ) :=
      {p | ¬ ShiftedCurlFloor ε (lambdaPlus p) (lambdaMinus p)}
    let arithFail : Set (Y × ℝ) :=
      {p | ∃ j : ℕ, 0 < j ∧ ∃ i : ℤ,
        |(j : ℝ) * f p - (i : ℝ)| < ε / (j : ℝ)^2}
    (curlFail =ᵐ[Q] arithFail) ∧
      Q curlFail = Q arithFail ∧
        Q curlFail ≤ M * (μ B * (ENNReal.ofReal c)⁻¹) *
          ENNReal.ofReal (4 * (2 * (R : ℝ) + 3) * ε)

end CriticalEmbedding.ThirdBatch08
```

## Six proof dependencies

| Node | Inputs | Output |
|---|---|---|
| 1. Ratio failure | Original `DiophantineRatio` definition in Correction Phase1 InterfaceChecks line 67 | Its negation at $f(p)$ is the strict existential defining `arithFail`, with every positive natural denominator and every integer numerator. |
| 2. Spectral identification | C’s public equivalence and `hplus`, `hminus`, `hratio` on the same full-$Q$ set | Pointwise arithmetic failure is the union of scalar failure $r<ε$ and shifted failure for these eigenvalues. Here $r=λ_+/\lvert λ_-\rvert=f(p)$. |
| 3. Equality of events | Nodes 1–2 and `hguard` on the same law | Discharge the $r<ε$ branch and use propositional extensionality pointwise to obtain `curlFail =ᵐ[Q] arithFail`. For the upper estimate alone the inclusion from shifted to arithmetic failure in node 2 uses no guard. |
| 4. Equality of masses | Node 3 and `MeasureTheory.measure_congr` | $Q(\mathrm{curlFail})=Q(\mathrm{arithFail})$ in the extended nonnegative reals. The Mathlib theorem accepts a.e. set equality even on an incomplete measurable space. |
| 5. Arithmetic estimate | B’s public theorem with the exact inputs through `hrange` | The original extended-real B bound for $Q(\mathrm{arithFail})$. This branch is independent of nodes 1–4 and consumes the original restricted-product domination. |
| 6. Combined check | Nodes 3–5 | Transport B’s bound with node 4, then return the a.e. equality, mass equality and bound together. |

The C test at `ShiftedCurlEquivalenceChecks.lean` lines 8–11 checks the pointwise negation identity as an anonymous example. It has no importable public name. Its three rewrites use the exported C theorem, `not_and_or`, and `not_le`. The integration can directly reuse those facts.

## Quantifiers and geometric interface

- $Y$ is an arbitrary measurable space, $μ$ a measure, and $B$ a measurable transverse set. The globally measurable $f$ has the absolute ordinary derivative floor $c>0$ for every $y∈B$ and every time in the full closed interval, including endpoints. The law $Q$ is dominated by $M$ times the restricted product over this precise box. There is no additional probability, finiteness or positivity requirement on $Q$, $M$, or $μ(B)$.
- The tolerance satisfies $0≤ε≤1$, with natural window radius $R$. Only its bounded observation range, the two spectral signs, the scalar guard and the ratio identity are a.e. hypotheses, all with respect to the same $Q$. The functions $λ_+,λ_-$ require no global measurability. The eigenvalues in the event are exactly those in the guard and ratio, with the original $\lvert λ_-\rvert$ factor inside the original shifted floor.
- Pointwise under the signs and ratio identification, let $Z=\{r<ε\}$, $F$ be shifted failure and $A$ be arithmetic failure. Then $F⊆A$ and $A\setminus F=Z\setminus F$. The guard kills this difference. The weaker condition that $Z\setminus F$ is null would also suffice for equality. Without either, `measure_mono_ae` still transfers the one-sided inclusion. The positive-reserve application separately requires $ε>0$.
- The geometric caller must identify the actual law, its coordinate support and density, the eigenvalues of the same sampled matrix, a suitable measurable observable, the full-interval derivative floor, and a uniform radius or a.e. range. If the exact physical event is wanted, a spectral reserve implying the a.e. guard supplies node 3. A normalized probability statement over several sites additionally needs their joint law and the appropriate control of simultaneous events. This check consumes the sampling data.

## Append-only progress and later acceptance

The inspected local `CriticalEmbedding/ThirdBatch08/PROGRESS.md` is 7,733 bytes and 134 lines, SHA-256 `1f1da62c7ee1880d3f02613c9942473c810a077d962704b1f577c47ef32ad4dd`, Git blob `28322fa14f9569cc43bf33e46839d2e11177abfc`. It consists of the historical T8-A validation, the reuse/remaining-obligation record, and the appended D phase-one and B/C queue snapshot. The final sentence records that Theorem 1, the all-dimensional sampling construction, and the complete physical inverse remain open. Earlier queue observations carry their own historical inspection times.

The coordinator can now check the latest main and issue ledger, reserve this sole downstream path if still complementary, publish the bodyless file and proof plan, and append a dated section to the latest progress bytes. The new paragraph can identify the actual registration and plan commits, two prerequisite producer identities, this bodyless-file hash, and its pending separate check. Prior sentences, tables, failures and historical queue statuses remain part of that prefix. If other records were appended in the meantime, retain their full text too. Verify the new bytes begin with the then-current entire file, with the new heading following it, before staging a publication against the then-current expected main commit.

After registration, phase-one publication, full readback by the coordinator and independent reviewer, and implementation authorization, work on the single new anonymous proof body may begin while the existing validation runs. Its new source is outside the 21 frozen inputs. All six current B/C/D sources, the 21-input freeze, and the six-target gate retain their existing scope. Once that B/C/D gate has finished, a separate fresh strict-native check and separate explicit Lake target can test this exact additional module and produce their own receipts. Record actual source hash, commands, exit status, and any warnings or failures in a subsequent append. An anonymous example supplies no new public theorem name for an axiom query. The prior queries for the B/C producers remain identified under their own runs. The candidate phase alone supplies no execution result.
