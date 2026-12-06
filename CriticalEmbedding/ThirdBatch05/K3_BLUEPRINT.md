# K3: closed root exceptions along a continuous parameter map

This is one further leaf under the existing Stress/Phase1/Nodes.json
BadCover node, TeX line 1513, and the already owned ThirdBatch05 root-exception
subgraph. It does not claim the original geometric T, bundle charts,
codimension covers, normal bundles or any other owner's paths.

The preceding 18-declaration packet was actually published and fully read back
at eec8e0561ac6299fbdd98d447f60ca8b032091f7. Its five production modules and
All/Checks remain unchanged. K2 is a separate candidate, not part of those
eighteen declarations.

## Intake and precise need

The root reviewed main d0ec2707e700a314bcbb668288c7f52f08c3329d, complete
nontruncated 12860-entry Merkle reconstruction, the unchanged nine shared
control/entry/pin blobs, and all 684 Issue 1 comments through 7461656685.
The reuse agent checked the original 1556 CriticalEmbedding Lean sources
against the source snapshot and the newly materialized K1/K2/C1 sources.
No same continuous-parameter local-regularity producer was found.

The elementary preimage of K2 is already available from IsClosed.preimage
when f is C1 at every parameter in P. There is no reason to add a wrapper for
that case. The actual chart application can supply ambient joint C1 only
at the parameters in the image of a continuous map g : Q → P.
The proposed theorem uses exactly those available germs. It does not assume
that the exceptional set is closed in all of P, or that f is regular outside
the image of g.

## Frozen public head

File: ParametrizedRootExceptions.lean
Namespace: CriticalEmbedding.ThirdBatch05
Public names: exactly the following one theorem.

```lean
theorem isClosed_two_or_singular_marked_zero_preimage
    {Q P E F : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Set E) (hK : IsCompact K) (f : P × E → F)
    (g : Q → P) (hg : Continuous g)
    (hf : ∀ (q : Q) (z : K), ContDiffAt ℝ 1 f (g q, (z : E))) :
    IsClosed (g ⁻¹' {p : P |
      (∃ z : K, f (p, (z : E)) = 0 ∧
        ¬ Function.Injective
          ((fderiv ℝ f (p, (z : E))).comp (ContinuousLinearMap.inr ℝ P E))) ∨
      ∃ a b : K, a ≠ b ∧ f (p, (a : E)) = 0 ∧ f (p, (b : E)) = 0})
```

Q is an arbitrary topological space. It need not be Hausdorff, compact,
metrizable, a manifold or a normed group. The map g need only be continuous;
injectivity, openness, surjectivity and differentiability are not required.
Only the mark space E is finite dimensional. P and F retain their arbitrary
real normed-space hypotheses, with no completeness assumption.
Empty Q, empty K, and constant g are included.

All derivatives are the ambient derivatives of the same original f on P × E.
The hypothesis is not ContDiffOn f (g '' univ ×ˢ K): such a relative hypothesis
on a possibly isolated or boundary mark does not control that ambient
derivative. A genuine open ambient chart containing the relevant points can
supply the required ContDiffAt germs.

## Dependency graph and one proof producer

1. **Continuous restriction.** Put j(q,z) = (g q, ↑z) on Q × K.
   Continuity of g and of the subtype inclusion gives continuity of j.
2. **Actual closed relations.** The local joint C1 germs give continuity of
   f ∘ j and of fderiv f ∘ j. Compose the latter with the fixed mark inclusion
   inr. Finite-dimensional-domain injective continuous linear maps form an
   open set. Thus the zero relation R and its noninjective-root subrelation S
   are closed in Q × K. No assumption that S is already closed is inserted.
3. **Actual local uniqueness.** At a regular root use the chain rule to
   identify the same mark derivative with the derivative of the fixed-parameter
   slice. Apply the existing ThirdBatch01 C1 producer, which itself imports
   our published U1. Pull its common ambient parameter neighborhood back by g,
   and its mark neighborhood back to K. The positive chord bound rules out
   two different zeros in that single product neighborhood.
4. **Compact projection.** Apply the published K1 theorem with parameter
   space Q. Its conclusion is definitionally the stated preimage.
5. **K2 consumer.** After the current frozen K2 development run has actually
   ended, replace only the K2 proof implementation with the g = id instance
   of this producer. The original K2 public head and its independent reader
   remain unchanged. Do not retain two copies of the same analytic proof.
6. **Independent checks.** Consume the full K3 head over four independent
   universes. Also consume g = Subtype.val for an arbitrary parameter subset:
   the same exceptional set is relatively closed without requiring the
   subset to inherit a normed additive group or requiring ambient C1 outside it.
7. **Native and publication gates.** Strict source/consumer checks, exact
   public types, actual #print axioms, explicit owned-module Lake build and
   independent source/receipt review. The C1 input must be the real owner's
   published source before the K2/K3 source packet is released. Use current
   main, expected_sha, force=false and complete readback.

Imports are directed:
U1 → ThirdBatch01.C1;
K1 + ThirdBatch01.C1 → K3;
K3 → K2.
K3 must not import K2 or All. No finite-dimensional lower-bound bridge,
zero-section frame chain rule, or generic compact projection is duplicated.

## Historical K2 run and implementation discipline

At this planning checkpoint, K2 source blob
456bcbed80802f45f8c917e87f9cd553361853b5 and its independent reader are frozen
in the single queued k2-development-01 run. That run uses a read-only exact
materialization of ThirdBatch01's already verified candidate
3947d5d401d1d04e8c8f9e4a543e4fadcf697b52. It is explicitly labelled
upstream-candidate, not a main-input verification or a source release.
Its real outcome, even if it fails, will be retained separately.

K3 currently has no canonical Lean body, no compiled declaration and no axiom
query result. This plan and the exact head are reviewed by the same original
reuse_bridge, proof and audit agents and must be published and fully read
back before implementation. The root alone runs native commands and writes
remote changes. There are no additional agents, branches or automatic jobs.

The prescribed-metric target is still only a proposition definition at the
public root. Neither this plan nor these local root-exception leaves discharge
Theorem 1 or the remaining original geometric proof.

