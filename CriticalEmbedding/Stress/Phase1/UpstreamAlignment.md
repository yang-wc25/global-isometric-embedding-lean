# Incidence and Coefficients: concrete Stress handoff

This is a phase-one source review of newly published upstream candidates.
It does not import their namespaces, amend the shared DAG, or assert that the
upstream geometric data exist. This document preserves the initial source
review; the later isolated proofs are recorded in `../Continuation.md`.
The two responsible reviewers read the fixed upstream files, and the Stress
lead independently read the Incidence coordinate interface, the Coefficients
handoff and `compactKernelGap`. No upstream module was recompiled by this review.

## Exact source identities

| Fixed commit and file | Git blob | Review scope |
| --- | --- | --- |
| Incidence `54a5bea694bb823489625c559856471fe29206f0`, `CriticalEmbedding/Incidence/Interfaces.lean` | `b105a8d5bb797c170a80d11f243941eb083934cd` | Row construction, synthesis direction and full-rank candidate. |
| Same commit, `CriticalEmbedding/Incidence/README.md` | `45814a0307c84e364018a3002b591ce756e82862` | G04 ordering, raw/actual split and first unproved producer. |
| Same commit, `CriticalEmbedding/Incidence/definitions-reuse.md` | `1151b9531030703ee7c91c25a055d659e13a7c5a` | Symmetric-square and projection reuse boundaries. |
| Coefficients `cd3d8708ff71209c1eb1585d19737c0830de69c7`, `CriticalEmbedding/Coefficients/Interfaces.md` | `178ae3636c3a978e30e5e6d8ecb71dc7121cdc1e` | C03/C05 exact mark, index, norm and quantifier agreement. |
| Same commit, `CriticalEmbedding/Coefficients/dependencies.json` | `739f96ce96a7678fe37e931b88f0dfaca5ebc1f1` | Raw election before G04, actual-kernel claims after G04. |
| Same commit, `CriticalEmbedding/Coefficients/Checks/CompactKernelGap.lean` | `1535f74062843d944c3379addfaa0cf508cd2320` | A proved fixed-ambient compactness bridge, with explicit positivity input. |
| Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Angle.lean` | `7bed4b186bd6902f6de43ef56b4a861dba3c33dd` | Lines 32–33 define `Real.Angle` as `AddCircle (2 * pi)`. |

The source files are in the same target project except for the already pinned,
Apache-2.0 Mathlib dependency. No outside source is copied or new Lake dependency
introduced. Upstream build claims remain those in the producer's own receipts;
the Stress verification records describe only their stated scopes.

## 1. The direction of the held map

In namespace `CriticalEmbedding.Incidence`, `coordinateMasterRows` (136–143)
uses the **same** substitution matrix `P` for the baseline and both formal
templates, producing the coordinate zero-coupling row table. This is a useful
constructor for keeping the actual data correlated.

`combinationLinearMap rows` (51–55) has source `Fin q -> Real` and target the
matrix space. Its kernel consists of linear relations among rows.
`BaselineCorankAtMostOne` (94–96) bounds that relation space.
`AllRowsIndependent` (146–148) defines pointwise injectivity of the synthesis
map on the whole parameter domain. It is a proposition definition, with no
proof or selection of a smooth family satisfying it.

Stress needs the other direction: contract those actual covariant rows with
the contravariant stress fiber to obtain

```text
held z : SymmetricSquare(TangentSpace x) ->linear (Fin q -> Real)
W z    : the actual kernel of held z
```

Before this is a geometric input, establish tensor transition compatibility,
smooth dependence, surjectivity at every complete mark, and a smooth kernel
subbundle with its specified metric and projection. The row-synthesis relation
kernel is not `W z`. The existing Stress `FiberInterface.lean` already has the
correct direction and uses the actual `held z` kernel.

Foundations' `symmetric_contraction_natural` supplies a fiberwise transition
identity; `stress_kernel_finrank` plus `dimension_split` computes the held
kernel rank **after surjectivity of the actual map is proved**. A projection
formula whose premise is surjectivity cannot supply that premise.

## 2. Keep the raw and actual-kernel branches separate

R04 supplies the named inventory. The raw Coefficients exclusions, integer
construction and linked/independent jet tests precede a common smooth choice
and G04's full-rank held row construction. Actual-kernel C04/C05 statements
follow that construction on the same `W`. The finite-window coupling step then
preserves the relevant strict bounds for the actual positively coupled family.

For Stress, the input is the zero-coupling smooth surjective held family
together with C05's zero-coupling named-row Gram floor. Stress first produces
`A_pre` on the fixed-energy spheres; the later Pencil elections may perturb
this within the same slow-variable sphere family to obtain the final `A₀`.
After those elections, fix that same `A₀` and transport the actual held kernels,
named rows and all relevant strict windows to one small positive coupling
interval. Requiring those final coupled windows before constructing the
Stress family would create a circular dependency. This corrects the earlier
wording, as requested in Issue 1 comment `7416866110`.

This does not require treating every additional
changing-rank basic-image claim grouped into C05.4 as an already settled input
or as a counterexample to the narrower Stress persistence problem.

The order is `C05(0) → Stress(A_pre) → Pencil(final A₀) → simultaneous
finite-window transfer of that A₀ → Installation`. Exact Schur-root equations
require their own continuation theorem from transversality and inverse bounds;
equality itself is not an open condition.

The Incidence producer locates its first unclosed geometric implication at
fixed-paper lines 361–365: sparse rank exclusion and one actual smooth scalar
family meeting the tests at all permitted flags. The Coefficients blueprint
also leaves nonlinear incidence codimension, the common real open class and
the simultaneous actual choice unproved. No published coordinate proposition
yet closes this producer chain.

## 3. C03 supplies two tests on one integer array

The Coefficients proposals use
`TorusMark p := Fin p -> AddCircle (2 * Real.pi)`. Unfolding `Real.Angle`
identifies this with the Stress angle carrier; no alternative torus or covering
map is introduced. The bridge must preserve the original integer array `b`,
the complete-mark projection and all named indices.

For that **same array**, C03.3 proposes:

- At least `ell = floor(7*n/5)` labels distinguish every two different torus
  points by their characters.
- At least `4*n - p + 1` readings are nonzero on every nonzero real tangent,
  where `p = floor(n/20)`. This is stronger than the `k = ceil(31*n/10)`
  availability required by Stress on its large-dimension tail.

These remain planned results. The material covector `alpha_i(x) = d psi_i(x)`
and the torus phase `b_i dot theta` are different expressions that must retain
their common original character/map construction and named index. They do not
permit independent choices. A real full-spark condition cannot replace the integral
character test on two distinct torus points.

## 4. The C05 Gram floor and the available compactness bridge

The candidate `FixedListGramFloor` quantifies one positive `kappa` before all
named `k`-element lists, complete marks, and stress vectors. Its reading is
the actual `mask_i(z) * Q(alpha_i(x), alpha_i(x))`, restricted to the actual
held kernel. Lists may contain zero masks. Continuous linearity, smooth
dependence and the identification with this physical reading are additional
provenance obligations; the candidate proposition alone does not enforce them.

The proved declaration
`CriticalEmbedding.Coefficients.Phase1Check.compactKernelGap` says that on a
compact parameter set, continuous operators `B(p)` and `G(p)` on a **fixed**
finite-dimensional inner-product source have a uniform positive quadratic
lower bound on `ker B(p)` if the quadratic evaluation is strictly positive on
every nonzero kernel vector. Kernel ranks may vary. This lemma requires no
trivialization of the kernel itself.

For the intended use, in each fixed ambient tensor chart take `B` to be the
actual held map and `G` the sum of normal operators of the actual masked
readings on the chosen named list. Prove continuity and identify the quadratic
form with the sum of squared readings. The still-missing pointwise detection
establishes strict positivity. A finite compact chart cover and comparisons
with the chosen bundle norm give a global floor for each fixed named list.
Take a positive finite minimum over all the finitely many named `k`-element
lists to obtain the required single `kappa` before the list quantifier; if that
index type is empty, any positive constant suffices. Neither the compactness
lemma nor its build receipt establishes actual detection or a common smooth
choice. The empty unit-kernel incidence causes no nonemptiness requirement.

C05.3 completes shorter named lists to `k` labels and takes the resulting rank
estimate on the **second marked fiber**. The count is `r0 = w + ell - k`;
subtracting first in `Nat` would truncate. No uniform separation angle between
the two sets of Riesz vectors is needed or available as marks collide.

The Stress integer tails `n >= 40` and `n >= 60` are unchanged: they certify
only this section's arithmetic. C05's absolute erasure budget and the bound
`k - D0 >= ceil(123*n/40)` remain separate upstream obligations. They have not
been absorbed into an asserted global threshold.

## Freeze status and next concrete producer

The coordinator's review at `62a455e528d6780822d5c4f66cdec69dae439cee`
explicitly retains phase one and does not freeze interfaces or the public DAG.
The Stress freeze request is Issue 1 comment `7416509668`. These newly read
packages refine that request; they do not discharge its actual-input obligation.
Once the true same-family held, character and named-row data are constructed
and their public signatures approved, the next Stress geometric producer is
the nonpolar incidence manifold and the fixed-coefficient projection with
surjective differential, followed by the relative topology branch described
in `Audit.md` and `Proofs.md`.
