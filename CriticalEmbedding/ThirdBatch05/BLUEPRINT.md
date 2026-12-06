# Third batch 05: complementary marked-root and equator leaves

Status at 2026-12-06 17:19 UTC: the five U1/K1/E1/E1H/E1N production
modules have 18 declarations verified by strict native Lean, explicit owned
Lake with --wfail, all actual axiom queries and a fresh nine-module output
prefix. U1 is already on main at 7793831c64ea1a9e96f47eb5c00ccff357395841;
the other seventeen declarations are the current continuation packet.
The unchanged default lake build passed separately. See RELEASE.md and
AUDIT.md for precise scope, byte identities, actual receipts and retained
failures. K2 remains a separate unverified local consumer candidate; the
prescribed-metric endpoint remains open.

This is an extension of the existing DAG, not a replacement ledger.
The public DAG and theorem entry remain unfrozen and unchanged.

## Provenance and ownership

- Source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
  Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
- Existing nodes: `CriticalEmbedding/Stress/Phase1/Nodes.json`:
  `BadCover` (S02, line 1513) and `Equator` (S03, lines 1525-1529).
- Initial target: `22fcd03a065211a384c9747eb23875d787b5e384`; refreshed:
  `d168aac74c00c613596481203a011b8d9bff09c8`.
- Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460505316
- The original Stress and NewBatch05 owners keep all their paths and geometric obligations.
  This window owns only `CriticalEmbedding/ThirdBatch05/`.

## U1: uniform marked chord lower bound

Let P, E, F be real normed vector spaces, f : P × E → F,
and D : (P × E) →L[ℝ] F. Suppose f has strict derivative D at (p₀,z₀).
Suppose μ > 0 and μ‖v‖ ≤ ‖D(0,v)‖ for every v in E.

The intended theorem returns a neighborhood U of p₀ and a neighborhood V of z₀
such that, for every p in U and z,z' in V,

    (μ / 2) * ‖z - z'‖ ≤ ‖f (p,z) - f (p,z')‖.

It has no completeness, dimension, convexity, or global differentiability assumption.
The same U and V work for all pairs in the indicated slices.

Exact mathematical dependency:
1. Mathlib `HasStrictFDerivAt.approximates_deriv_on_nhds`, with error μ/2.
2. A product neighborhood contained in its approximation domain.
3. For two inputs with identical p the difference is exactly (0,z-z').
4. The norm on the product of normed spaces is max, so the source difference
   has norm ‖z-z'‖. The reverse triangle inequality gives the conclusion.

Planned Lean head (namespace `CriticalEmbedding.ThirdBatch05`;
declaration may use harmless binder/parenthesis elaboration repairs):

```lean
theorem exists_uniform_mark_chord_lower_of_bound
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {D : (P × E) →L[ℝ] F}
    {p₀ : P} {z₀ : E} {μ : ℝ}
    (hf : HasStrictFDerivAt f D (p₀, z₀))
    (hμ : 0 < μ) (hD : ∀ v : E, μ * ‖v‖ ≤ ‖D (0, v)‖) :
    ∃ U ∈ 𝓝 p₀, ∃ V ∈ 𝓝 z₀,
      ∀ p ∈ U, ∀ z ∈ V, ∀ z' ∈ V,
        (μ / 2) * ‖z - z'‖ ≤ ‖f (p, z) - f (p, z')‖
```

## Cross-window split after simultaneous registration

After this window's initial claim 7460505316, ThirdBatch01 registered TB01.C
in comment 7460519624 with the same finite-dimensional and coalescing-root output.
Comment 7460570369 explicitly releases our planned U2/U3 implementation and names:
ThirdBatch01 can import the single arbitrary-dimensional U1 producer above and
supply its original C¹ / finite-dimensional / filter consumers.
No U2/U3 canonical source will be written here. This records our own narrowed
claim; it does not change the other window's claim or count its unfinished work as proved.

## K1: compact-mark root exception closedness

This is a purely topological input to the original BadCover node. Let P,K be
topological spaces with K compact, and let R,S ⊆ P × K be closed sets.
R is the root relation and S is a singular-root relation.
No inclusion S⊆R is required by the generic theorem.

At every (p,z) in R but not in S, assume there are open sets U,V containing p,z
such that for every p' in U and z₁,z₂ in V,

    (p',z₁) ∈ R → (p',z₂) ∈ R → z₁ = z₂.

Then the following subset of P is closed:

    { p | (∃ z, (p,z) ∈ S) ∨
          ∃ z₁ z₂, z₁ ≠ z₂ ∧ (p,z₁) ∈ R ∧ (p,z₂) ∈ R }.

Planned file: `CompactRootExceptions.lean`; namespace unchanged.
P and K need not be metrizable, locally compact, or nonempty.
An empty K is permitted. Compactness is used only for projection.

Proof graph:
1. In P × (K × K) put both root equations and the condition
   (z₁≠z₂ or (p,z₁)∈S).
2. This relation is closed. A good diagonal point has a common open rectangle
   from local uniqueness and a neighborhood avoiding S; no pair satisfying the exceptional relation can occur there.
   The off-root cases follow from closedness of R.
3. Its projection to P is closed because K × K is compact.
4. Union with the separately closed projection of S gives the stated exception set.
   The explicit union permits S to include points outside R.

An equivalent proof may directly show the complement open using the compact
projection of roots outside V. These are the same mathematical statement.

For the original geometric application, use S consisting of actual roots where
the mark derivative is noninjective. Under a change of target frame s'=C s,
D_z s'=C D_z s+(D_z C)s, so derivative-rank invariance is used only at roots.
The application must still prove R/S closed and construct the actual local
coordinate rectangles. No whole geometric T, rank-stratum dimension or
countable smooth-image cover is claimed here.

## E1: actual-radius equatorial formula

For a real inner product space E, define h = ⟪u,a⟫ and b = a - h • u.
For all real t use the total formula

    H(t,u,a) = (t*h) • u + sqrt(1 + (1-t²)*(h/‖b‖)²) • b.

The geometric hypotheses are ‖u‖=1, b≠0 and 0≤t≤1.
There is no completeness or finite-dimensional hypothesis.
The radius is the actual ‖a‖, so this is already a positive-radius statement.
The formula is exactly the source's positive equatorial scaling because

    k²‖b‖² = ‖b‖² + (1-t²)h² = ‖a‖² - (t*h)².

Planned public declarations:
- `equatorialRetraction`: the displayed total function.
- `equatorialRetraction_one`: H(1,u,a)=a.
- `equatorialRetraction_of_inner_eq_zero`: an equatorial point is fixed at every time.
- `equatorialRetraction_neg_axis`: H(t,-u,a)=H(t,u,a).
- `equatorialRetraction_inner`: ⟪u,H(t,u,a)⟫=t*⟪u,a⟫.
- `equatorialRetraction_norm`: ‖H(t,u,a)‖=‖a‖ under the geometric hypotheses.
- `equatorialRetraction_nonpolar`: the perpendicular component remains nonzero.
- `equatorialRetraction_zero_inner`: H(0,u,a) lies on the equator.
- `continuousAt_equatorialRetraction`: joint continuity in (t,u,a) at b≠0.

Proof plan: orthogonal decomposition; real square-root identities on a positive
radicand (at least 1); continuity of division away from ‖b‖=0.
The axis-sign identity is essential for descent from a chosen unit left covector
to its unoriented projective line.

No claim is made that this retraction preserves rank at least three.
The source retracts the nonpolar incidence before deleting the exceptional set.
Applying it to the entire incidence, scaling the polynomial, gluing moving
fibers and handling the orientation local system remain with the original owner.

### E1H: typed relative homotopy, a refinement of the claimed E1 leaf

This interface was independently reviewed by the original reuse and audit
agents and recorded here at 2026-12-06 16:37 UTC before implementation.
It refines the already claimed single-sphere E1 output within the same owned
path; it does not acquire any moving-incidence, projective-gluing, or original
Stress path. GitHub is currently returning an account rate-limit error, so this
local appendix was not yet published to main or Issue 1 at that time. It was
not counted as a native verification; the single-sphere E1 claim remained in
force throughout the rate-limit interruption.

New file: `EquatorialHomotopy.lean`. Imports: E1 and
`Mathlib.Topology.Homotopy.Basic`. For the same real inner product space E,
arbitrary `u : E`, `R : ℝ`, set

```lean
abbrev NonpolarSphere (u : E) (R : ℝ) :=
  {a : E // ‖a‖ = R ∧ a - ⟪u, a⟫_ℝ • u ≠ 0}
def nonpolarEquator (u : E) (R : ℝ) : Set (NonpolarSphere u R) :=
  {a | ⟪u, (a : E)⟫_ℝ = 0}
```

The remaining four public declarations use `hu : ‖u‖ = 1`:

1. `equatorProjection` is a continuous map from `NonpolarSphere u R` to
   `nonpolarEquator u R`, with value `equatorialRetraction 0 u a`.
2. `equatorProjection_comp_subtypeVal` states that this projection composed
   with the equator inclusion is the identity on the equator.
3. `nonpolarEquatorialHomotopy` has type
   `ContinuousMap.HomotopyRel (inclusion.comp projection)
   (ContinuousMap.id (NonpolarSphere u R)) (nonpolarEquator u R)`.
   At time zero it is inclusion after projection; at time one it is the
   identity. Its reversal has the usual deformation-retraction direction.
4. `nonpolarEquatorialHomotopy_apply` identifies its ambient value at
   `(t, a) : unitInterval × NonpolarSphere u R` with
   `equatorialRetraction (t : ℝ) u (a : E)`.

Dependency edges: E1 norm and nonpolarity preserve the subtype; E1 joint
continuity gives a continuous map on the time/product domain; E1 zero-height,
time-one, and equator-fixed identities supply the projection and relative
endpoints. No positivity, nonemptiness, completeness, or dimension assumption
is added. In particular, empty spheres cause no exception. This packages the
single-sphere result only and does not discharge the unpaid geometric edges.

## Subsequent narrowly scoped leaves

`K2_BLUEPRINT.md` specifies a compact-subset differential-equation consumer of
K1 and ThirdBatch01's finite-dimensional C1 chord producer. It uses the actual
ambient `fderiv` at points of `P × K`; no geometric bundle closedness is assumed
to have been established. The finite-dimensional producer is not duplicated.

`E1N_BLUEPRINT.md` specifies the actual E1 formula's naturality under a real
linear isometry. It adds no moving-incidence or projective-gluing ownership.
These heads were registered in Issue 1 comment 7461022390 after the latest
claim review. The exact heads and dependency edges were reviewed before implementation,
when both proof bodies were still unwritten. E1N is now included in the verified
18-declaration packet. K2 has a complete local candidate but has not undergone
native verification and is excluded from that packet.

## Execution and release gates

### K3 continuation after the eighteen-declaration release

`K3_BLUEPRINT.md` and `k3-declaration.txt` record the next precise BadCover
leaf. For a continuous parameter map `g : Q → P`, with Q any topological
space, it requires ambient joint C1 only at `(g q, z)` for `z : K` and
proves that the same singular-or-two-root parameter set has closed preimage
in Q. This covers genuine parameter chart domains without imposing global
regularity outside the image of g. The future K3 module is the unique general
proof producer; the frozen K2 public head becomes its `g = id` consumer.
The current frozen K2 development run must end before its body is refactored.
K3 has no canonical Lean body or native result at this planning checkpoint.
The eighteen released declarations and their two entry files are unchanged.

### Gates retained from the initial plan

Only the three originally started direct agents are used. Root serializes native
Lean/Lake compilation and remote writes. Before integration, publish this diagram
and the exact intended interfaces; proof implementation follows.

For the new modules: compile with the exact locked toolchain/dependencies,
run a fresh `#print axioms` on every exported declaration, record stdout/stderr,
exit code and source identities, and independently review the source and signatures.
Only the standard Lean axioms are permitted. A checker source is not a successful
query until its native process has actually exited successfully.

Run the unchanged default `lake build` and independently compile the public entry;
these only elaborate `Foundations.Target` in the current repository. They cannot
certify Theorem 1. No proof of the prescribed-metric endpoint is claimed here.

The first cache attempt failed with no disk space and the executor then lost
the local working directory. Version queries had succeeded; no new proof build
had run. This failure is retained and will not be relabelled by later successes.


### K4: actual bundle sections over compact manifold marks

[Claim 7462519288](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7462519288)
adds one complementary BadCover leaf under the existing K1 subgraph.
`K4_BLUEPRINT.md` freezes its complete imports, 1267-byte public head and five
private proof obligations; `k4-declaration.txt` contains the same head verbatim.
`SectionRootExceptions.lean` will be the sole producer and `K4Checks.lean` its
independent consumer. This phase-one update contains no K4 proof body or native
result. Both full readbacks precede implementation.

K4 starts from joint ambient C¹ germs of the same section of a possibly
nontrivial bundle over the actual compact mark manifold. It proves the closed
relations and local root rectangles required by K1. B10 already pays zero-point
frame independence, and C1 already pays Euclidean root separation; neither is
reimplemented. The conclusion tests the actual mark tangent space, not a radial
ambient extension of a sphere or a pair of projective representatives.
The original Stress geometric inputs and full BadCover remain with their owner.

K2/K3 remain separate frozen candidates pending their actual native gates;
the accepted published declaration count stays eighteen.


### Q1: smooth structure on a quotient covering

[Claim 7463117653](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7463117653)
adds one generic input to the existing BadCover subgraph. `Q1_BLUEPRINT.md`
freezes its five private proof obligations and complete public head; the same
670-byte head is in `q1-declaration.txt`. The only producer is
`SmoothQuotientCovering.lean`, with `Q1Checks.lean` as independent consumer.
The given quotient covering and smooth fixed deck actions determine the exact
covering-induced ChartedSpace. Q1 will prove its IsManifold property and a
local diffeomorphism for that same projection, using the existing Mathlib
atlas composition theorem. No smooth quotient or local inverse is assumed.

The original concrete projective mark, sign covering witness, target bundle
and actual section remain with Stress/P02. Yang's completed planar antipodal
and periodic torus special cases are retained. This phase-one update contains
no Q1 proof body or native result. The current 15 frozen native inputs and the
accepted count of eighteen are unchanged. The K4 publication post-receipt is
included in `verification/k4-plan-publication.json`.
