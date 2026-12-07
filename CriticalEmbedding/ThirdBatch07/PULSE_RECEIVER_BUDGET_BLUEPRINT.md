# R13 and R14 public producer signatures (revision 2)

The four statements keep the complete approved anonymous binder lists and targets. This revision gives the original election and installation owners importable theorems. Version 1 of the anonymous proposals, its token plan and its review remain separate historical drafts.

## Paths and byte rule

The four proposed paths relative to CriticalEmbedding/ThirdBatch07 are PulseReceiverValue.lean, PulseReceiverValueIndependentChecks.lean, PulseReceiverLength.lean and PulseReceiverLengthIndependentChecks.lean. Each producer uses the namespace of its basename. Each independent reader imports just its producer, opens the necessary existing namespaces and notation, checks and prints axioms for the fully qualified public names, and exercises every full anonymous head by application to the corresponding public theorem.

For each recorded head replace its initial seven bytes `example` by `theorem <name>`. Retain the following space, all binders, assumptions, lets and targets, and one LF after the final expression. The reverse replacement recovers the original anonymous head. The code blocks are signatures only. No proof, definition or test result is included.

| Producer | Theorem | Original anonymous bytes / Git | Public head bytes / Git |
| --- | --- | --- | --- |
| PulseReceiverValue | exists_pulse_receiver_value_bound | 664 / 66507e90a7f64622d167dd320421c2743a70f710 | 698 / b9fc099251ca5bc7f25c4d0921d1c5f34811b258 |
| PulseReceiverLength | acceleration_norm_sq | 544 / 592df646492ebedcab60c004485dc2ed147b6eac | 565 / fd5995196b17dd717578b7b47b77e8cf67d29978 |
| PulseReceiverLength | scalar_length_model | 496 / afcc7f6ae8f082349b1073b2d463c425f7311214 | 516 / 4bcd9612100550f98c44ca569acef0b4330b3123 |
| PulseReceiverLength | exists_pulse_length_older_width_budget | 1090 / bf0ec36cad165ad163a1cb2d623b69f2bff54520 | 1129 / 51937b893840ae44cea996ee4ed32adbb89bc926 |

## PulseReceiverValue.lean

```lean
import CriticalEmbedding.Installation.PulseWindowReserve

open CriticalEmbedding.Installation

namespace CriticalEmbedding.ThirdBatch07.PulseReceiverValue

theorem exists_pulse_receiver_value_bound (m : ℕ) :
    ∃ B > (0 : ℝ), ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
      ∀ (p : F) (weight : Fin m → ℝ) (weak : Fin m → F),
        inner ℝ p p = 1 →
        (∀ i, |weight i| ≤ 1) →
        (∀ i, weight i ≠ 0 → inner ℝ p (weak i) = 0 ∧ inner ℝ (weak i) (weak i) = 1) →
        ∀ (θ h lam ε X χ part : ℝ), 0 < ε → 0 ≤ X → |χ| ≤ X →
          let K := PulseWindowAcceleration.acceleration p weight weak θ
          let q0 := -2 * h * χ * ‖K‖ * lam / ε^2
          (q0 ≠ 0 → 0 ≤ part ∧ part ≤ 1) →
          |part * q0| ≤ 2 * |h| * X * B * |lam| / ε^2

end CriticalEmbedding.ThirdBatch07.PulseReceiverValue
```

## PulseReceiverLength.lean

```lean
import CriticalEmbedding.Installation.PulseWindowReserve
import CriticalEmbedding.Installation.PeriodicJointJets
import CriticalEmbedding.Installation.NativeAccelerationJets

open scoped BigOperators ContDiff
open CriticalEmbedding.Installation
open CriticalEmbedding.Installation.NativeAccelerationJets

namespace CriticalEmbedding.ThirdBatch07.PulseReceiverLength

theorem acceleration_norm_sq {m : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : F) (w : Fin m → ℝ) (v : Fin m → F) (θ : ℝ)
    (hp : inner ℝ p p = 1)
    (hv : ∀ i, w i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) :
    ‖PulseWindowAcceleration.acceleration p w v θ‖^2 =
      (1 - ∑ i : Fin m, w i *
        (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
        (PulseWindows.profile i θ)^2)^2 +
      ∑ i : Fin m, (w i * PulseWindows.profile i θ)^2

theorem scalar_length_model (m : ℕ) :
    let square := fun z : (Fin m → ℝ) × ℝ =>
      (1 - ∑ i : Fin m, z.1 i *
        (PulsePrimitive.periodMean (2 * Real.pi) (fun t => (PulseWindows.profile i t)^2))⁻¹ *
        (PulseWindows.profile i z.2)^2)^2 +
      ∑ i : Fin m, (z.1 i * PulseWindows.profile i z.2)^2
    (∀ z, 0 < square z) ∧
      ContDiff ℝ ∞ (fun z => Real.sqrt (square z)) ∧
      ∀ u : Fin m → ℝ, Function.Periodic (fun θ => Real.sqrt (square (u, θ))) (2 * Real.pi)

theorem exists_pulse_length_older_width_budget (m g : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ H > (0 : ℝ), ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X],
      ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F],
      ∀ (O S : Set X), IsOpen O → S ⊆ O →
      ∀ (r : {t : ℝ // 0 < t}) (offset : ℝ)
        (p : X → F) (w : X → Fin m → ℝ) (v : Fin m → X → F) (ψ : X → ℝ),
        ContDiffOn ℝ g w O → ContDiffOn ℝ g ψ O →
        (∀ x ∈ O, inner ℝ (p x) (p x) = 1) →
        (∀ x ∈ O, ∀ i, |w x i| ≤ 1) →
        (∀ x ∈ O, ∀ i, w x i ≠ 0 →
          inner ℝ (p x) (v i x) = 0 ∧ inner ℝ (v i x) (v i x) = 1) →
        (∀ j : ℕ, 1 ≤ j → j ≤ g → ∀ x ∈ S,
          (r : ℝ)^j * ‖iteratedFDeriv ℝ j w x‖ ≤ R) →
        (∀ j : ℕ, 1 ≤ j → j ≤ g → ∀ x ∈ S,
          (r : ℝ)^(j-1) * ‖iteratedFDeriv ℝ j ψ x‖ ≤ R) →
        JetBudget g r O S
          (fun x => ‖PulseWindowAcceleration.acceleration (p x) (w x) (fun i => v i x)
            (offset + ψ x / (r : ℝ))‖) H

end CriticalEmbedding.ThirdBatch07.PulseReceiverLength
```

## Dependencies and consumption order

1. R13 imports PulseWindowReserve. Its true K and pre-field upper bound B bound the actual unscaled H4 slow coefficient, including the supported-copy normalization and the fixed epsilon denominator. Its public reader uses the full former R13 anonymous statement. No new bare pulse reserve is introduced.
2. R14 imports PulseWindowReserve, PeriodicJointJets and NativeAccelerationJets. The first public identity needs the real plane-fibre acceleration and only the active weak unit; the second establishes positivity, smoothness and periodicity of the orientation-free scalar square root. Both depend only on the original finite angular windows. They have independent full-head reader applications.
3. The third public theorem consumes the first two and the old compact-cylinder composition estimate. At an observed physical x apply z -> x+r*z on its open preimage; the paid raw derivative powers are r^j for weights and r^(j-1) for the true potential. Return to the physical older-width JetBudget with the same affine identity. Its estimate precedes both ambient types, O, S, the positive width, arbitrary constant offset and all fields except the supplied R ceiling. Its independent reader must use that entire quantified type.
4. The terminal coefficient owner can import both producers to obtain the true value and older-width parts of the pulse factor. It still supplies a chart/germ identification of the actual K, the genuine material weights and phase with a uniform R at the point at which scales are selected, all remaining mask/copy/character terms, and the old normal-history model errors and true donor-column inputs. This is a conditional I02c/H7 contribution. The width theorem permits m=0 and g=0 and imposes no derivative condition on the individual marked normals. A zero-window value identity supplies no pulse mean-zero property.

The original anonymous files are c07-pulse-receiver-value-consumer-candidate.lean.txt (2279 bytes, Git 5b5e0bb5d1548eae660d501689d3a675fc387cf5) and c07-pulse-receiver-length-and-older-width-candidate.lean.txt (3762 bytes, Git bcde034ed06fc477e047f8b8a86354dcbe9beb42). The six-step mathematics and original-source survey are recorded in c07-pulse-receiver-phase1-dependency-and-token-plan.md and c07-pulse-receiver-scalar-reuse-and-quantifiers.md. The paths and public declaration inventory in this revision supersede the private implementation proposal in the earlier plan.

## Publication gate and refinement of the existing I02c/H7 graph

Issue 1 comment 7467567018 registers precisely these four paths and four public names. The earlier private-only drafting plan is preserved under history; this public revision governs implementation. In the two-component argument above the actual fibre is an arbitrary real inner-product space, as the quantified types state.

| Leaf | Immediate inputs | Output |
| --- | --- | --- |
| R13.V1 | Existing PulseWindowReserve.exists_uniform_reserves | B selected before any actual fibre or angular reading |
| R13.V2 | V1, the exact signed q0, supported copy normalization, positive epsilon | The named full signed value statement |
| R14.L1 | Existing no-window/one-active-window identities and disjoint supports | Actual longitudinal/transverse decomposition |
| R14.L2 | L1 and the true active marked-unit conditions | acceleration_norm_sq |
| R14.L3 | The finite sum of squares and the identity 1=L+sum(d_i f_i b_i) | Positivity at every real weight and angle |
| R14.L4 | L3, profile smoothness/periodicity and ContDiff.sqrt | scalar_length_model |
| R14.L5 | L4, the compact finite weight cube, PeriodicJointJets | A joint ceiling selected before the later source and fibre |
| R14.L6 | Actual w/psi at x+r*y and exact centered-rescaling | Positive input jets from the two stated physical powers |
| R14.L7 | L2, L5, L6 and equality on all O | exists_pulse_length_older_width_budget |

The proof role will implement R13 and the first two R14 statements in separate intake fragments. The reuse role may implement the exact-rescaling bridge for the third R14 statement in a separate intake fragment. The original independent reviewer supplies the complete independent anonymous applications. Root alone assembles owned modules and conducts native commands. These are the same original three direct agents; no descendant or extra team is introduced.

The four exact complete heads and their reversible named/anonymous byte identities are archived in interfaces/HEADS.json. Source templates have no bodies. Implementing bodies starts only after this entire phase-one packet has been published on latest main by expected_sha with force=false and both root and the original independent reviewer have completed fixed-commit full readback. The later gates are actual targeted Lake compilation, strict producer and independent reader invocations, unabridged public types and actual named standard-only kernel-axiom queries. All/Checks remain unchanged until acceptance.

Import inventory currently requires 18 Mathlib modules beyond the restored 3371 and four unavailable globalEmbedding outputs. Sixteen of those Mathlib modules have identified same-pin providers; two Mathlib modules and the four global outputs still require genuine isolated construction unless a complete verified provider is obtained. The archive contains the exact closure and source/provider observations. It records no materialization or native success for these new dependencies and changes no package pin. The original Q1 validation context remains separate.
