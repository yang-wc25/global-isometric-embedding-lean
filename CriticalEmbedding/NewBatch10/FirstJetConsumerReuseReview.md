# First-jet consumers: reuse after the T19–T27 release

## Verified boundary

This is a source and mathematical integration review at main
[b304a112525dc2d1864477d9b21f3902f4d808f7][release-commit] and Issue #1 through
comment 7458317295 (593 comments). It creates no claim, public Lean name or
canonical Lean source. The accepted T19–T27 sources and their native receipts
are already in that commit. B10 has 106 published names, comprising 89 theorem
declarations and 17 definitions. The native release checked 57 explicit targets,
the default Lake build, the ordered 106-name axiom query and the eight full
public types. These results do not prove the manuscript's Theorem 1. This review
does not report another native run or a compiled geometric consumer.

The same three direct agents reviewed definitions/reuse, mathematical inputs and
independent ownership. All described geometric assembly remains with its original
owner. The original execution entry failed a subsequent read-only pwd probe
before process creation with HTTP 502; no new Lean result follows from that probe.
The completed release receipts remain valid. Historical R3/R4 remain UNKNOWN and
the original full-main R5 remains UNEXECUTED.

## 1. Joint smoothness supplies the actual slice derivative

At the fixed globalEmbedding pin 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b, import
Upgrade.SupportedPartialHessianSmooth. For real normed spaces P, X and Y,
GlobalEmbedding.Upgrade.contDiffOn_actual_spatial_fderiv takes an arbitrary open
set Ω in P × X and joint smoothness of F on Ω. It returns joint smoothness on
that same Ω of

    z ↦ fderiv ℝ (fun x ↦ F (z.1, x)) z.2.

The declaration does not require Ω to be a rectangle or require finite
dimensionality. Its proof first differentiates F on the open set and then
restricts the derivative to the continuous linear inclusion inr. The preceding
actual_spatial_fderiv_eq_joint records the exact equality. Thus the product of
hf and this existing theorem supplies the hJ input of T25 for the actual
uncurried family. Calling ContDiffAt.fderiv_right without identifying this
slice would only produce the total derivative field. [Fixed source, 24–63][spatial]

The scalar atlas implementation already follows the same restriction in
Coefficients/Continuation/GlobalJetAtlasCharts.lean. The separate finite scalar
family in Incidence/JointJetFamily.lean also has actual jointly smooth first jets
and finiteFirstJet_vertical_surjective. The latter uses the specific
FiniteJetParameters A ι family and I.Boundaryless. It is not a theorem that an
arbitrary normal-bundle parameter family has full first-jet rank. [Scalar family][scalar]

## 2. Actual parameter responses give the parameter-jet derivative

The fixed module Round2.ProbeBridgeIncidenceParameterSmooth exports the generic

    GlobalEmbedding.Upgrade.actual_parameter_spatial_fderiv_comm.

For the same jointly smooth F : P × X → Y it states, for each parameter
direction d,

    D_a [a' ↦ D_x F(a',x)](d)
      = D_x [y ↦ D_a F(a,y)(d)].

There is no affine-parameter hypothesis. Put r_d(y) = D_a F(a,y)(d) and
J_x(a) = (F(a,x), D_x F(a,x)). Product differentiation gives
D_a J_x(a)(d) = (r_d(x), D r_d(x)). Consequently a proof that these jets for
one fixed parameter basis span Y × (X →L[ℝ] Y) gives surjectivity of the actual
parameter derivative. The finite-basis range/span argument is ordinary linear
algebra; it does not permit choosing a new parameter space after choosing x.
The same module's ProbeGeometry.atlas_firstJet_parameter_derivative_eq is a
specialized consumer for its own ProbeGeometry, not an identification with the
Reference family. [Generic mixed derivative, 21–76; specialized use, 88–105][mixed]

For an affine finite family the already accepted T20
hasFDerivAt_firstJet_sum_smul is an alternative. A parameter-independent
background differentiable at the same material point x can first be split off
by the material derivative sum rule. Its fixed jet then adds a constant to
the parameter map. Parameter independence alone does not give this material
differentiability. Neither route pays for the geometric construction of the
response columns.

## 3. T27 requires a parameter neighborhood equality for the actual family

Fix a readout ρ : Y → Z. Its first-jet model is
Φ(y,D) = (ρ(y), Dρ(y) ∘ D). Accepted T27 states that DΦ is onto at (y,D)
when ρ is C² there and Dρ(y) has the supplied continuous linear right inverse.
It does not require ρ(y)=0 and does not require finite-dimensional spaces.
[Exact accepted source][postcomp]

To use it for ρ ∘ F(a,·), fix x. On a parameter neighborhood where the actual
material slices are differentiable and ρ is differentiable at their values,
the material chain rule gives

    J_(ρ∘F),x =ᶠ[𝓝 a] Φ ∘ J_F,x.

Use Filter.EventuallyEq.fderiv_eq and then fderiv_comp at a.
At a point where D_a J_F,x is itself surjective (for example by the
response-span criterion in Section 2), joint smoothness differentiates J_F,x
and T27 makes the composition surjective. T27 alone does not supply
surjectivity of D_a J_F,x. A value equality only at a does not justify
this differentiation. A readout depending on the material point or on the
parameter has additional derivative terms, which this fixed-readout argument
does not erase. [Neighborhood congruence, 258–262][congr] ·
[Chain rule, 177–179][chain]

## 4. Equal-dimensional consumers can use T26 directly

T26 is
ae_surjective_fderiv_at_zero_of_total_submersion_of_finrank_eq.
Its actual hypotheses include dim X = dim F, a common open
S ⊆ (Fin p → ℝ) × X, and joint smoothness of the same family on S.
The total-derivative surjectivity hypothesis is needed only at zeros with a
nonsurjective material derivative. A family whose parameter derivative is onto
at every relevant point supplies a stronger sufficient input: use the total
direction (h,0). [Exact accepted source][equal]

| Original node | Same actual family and sufficient derivative | Remaining original-owner inputs |
| --- | --- | --- |
| Reference L15 | In a genuine chart of the rank-n normal bundle, write the fiber coordinates of s₀ + Σ aⱼ vⱼ. The fixed global vⱼ span each true fiber; the parameter derivative h ↦ Σ hⱼvⱼ remains onto after the same fiber-coordinate isomorphism. Material and target dimensions are n. | Construct the normal bundle, actual smooth charts and family; identify the coordinate derivative with the vertical derivative of the same section; obtain one parameter for all charts. |
| Reference L12 | For an off-diagonal chart pair use H(P,x,y)=P(b₀(x)−b₀(y)). The secant w is nonzero because the same b₀ is injective. Choose ℓ with ℓ(w)=1; the parameter change v ⊗ ℓ maps w to any prescribed v. Both material and target dimensions are 2n. | Construct the actual chart-pair domain and same matrix family; combine regular double points with the immersion condition in one parameter choice. |

On a compact Hausdorff smooth base, with finite-dimensional base and fiber
models, an actual smooth vector bundle and the support-neighborhood data U,hU,
Stress.exists_finite_supported_spanning_sections provides a finite family of
smooth sections spanning every fiber, with controlled closed supports. It has
no connectedness or orientation hypothesis. A coordinate statement is obtained
by applying the actual trivialization to its value span. [Existing supported sections, 58–98][sections]

For L15 this avoids a separate proof of full first-jet rank. For L12 it avoids
rebuilding the equal-dimensional critical-value argument in each matrix pivot.
These are source-reviewed applications, not new compiled Reference results.

The section homotopy in L16 has material dimension n+1 and target rank n, so it
cannot be substituted into equal-dimensional T26. T25 supplies a route when the
actual full parameter first-jet derivative is onto at the bad zeros. The
relative end collars and the concrete parameter family still have to be proved.
Likewise the immersion election at target dimension 2n uses normalized nonzero
tangent directions, of dimension 2n−1. Strict avoidance on the full
2n-dimensional tangent bundle would not pay the necessary strict inequality.
[Reference L06–L17][reference]

## 5. The same parameter must work on all charts

Coefficients.Continuation.existsCommonInPositive takes one measure μ, one
positive-measure set U and a countable family of μ-almost-everywhere predicates.
It produces one parameter in U satisfying all of them. The companion
existsAvoidingCountableNull accepts the bad sets directly. Their source does not
require measurability of each good predicate. [Common election, 19–33][common]

The caller must first put all chart assertions in the same parameter space and
measure; it may not pick an unrelated coefficient vector in every chart.
Finite-dimensional coordinate transport and the existing Haar-measure APIs can
be used where necessary, but an actual coordinate change must also transport
the family, its domain and derivatives. The size of this finite parameter
space may depend on the manifold; it is not an additional target dimension or
an antecedent lower bound on n.

Nondegenerate equal-dimensional zeros are locally isolated. For L15 the zero
set is closed in compact M, so the existing regular-level local graph theorem,
the discreteness criterion and compactness give finiteness. For L12 the
material domain (M × M) ∖ Δ is not compact. Reference L13 must first use the
immersion's local injectivity and compactness to exclude an open neighborhood
of the diagonal; the double-point set is then closed in its compact
complement. Relative closedness and discreteness in (M × M) ∖ Δ alone would
not prove finiteness. None of these arguments makes a positive-dimensional
transverse zero set finite.

## 6. Disconnectedness, orientation and cancellation

The public Foundations/Target.lean quantifies the absolute threshold before
M and g. Its manifold assumptions are compactness, Hausdorffness, smoothness
and absence of boundary; it has no ConnectedSpace, orientation or
parallelizability binder. The same F must satisfy smoothness, embedding,
injectivity of its differential and the exact prescribed metric.
[Current target][target]

The paper fixes a connected component before defining the relative Euler
count. The existing NormalEulerComponentReview.md already specifies C × C for
the parity argument. One can restrict the same transverse difference homotopy
to C × C × [0,1]; this block is open and closed. The reversal involution pairs
the original off-diagonal labels that continue under the push-off. It need not
pair the actual pushed-off solution coordinates. Restricting only to C × M
would not preserve label reversal. [Existing component review][components]

The ambient orientation identifies the base and normal orientation systems,
so each component has its own integer count without requiring orientability.
A vanishing sum over different components cannot replace a zero count on each
component. The B01 cancellation handoff consistently fixes the same i⁺,
the same chosen N′ and the same rank-n bundle E′, places the two opposite
simple zeros in the same component, and keeps the old section on an open
collar. Only the compactly supported change is smoothed; final global
normalization is a later operation and need not retain old nonunit values.
The actual two-zero disk and bundle trivialization remain Reference L26
inputs. [Existing B01 cancellation handoff][cancel]

No additional final-embedding gluing theorem is called for by the current
target or these producers. If a later producer imposed connectedness, a
separate audit would have to track a common threshold and target dimension;
translation of separated compact images also needs a positive-dimensional
target. This observation is not a new premise of Theorem 1.

## Source identities and ownership

All links below are immutable. The source identities used for the principal
new reuse checks are:

| Source | Git blob |
| --- | --- |
| SupportedPartialHessianSmooth.lean | 7a9bb04cccd8872eb75915f0c2ec8e2049a5be0b |
| ProbeBridgeIncidenceParameterSmooth.lean | 9b885206fcadbb967f497d14b7e782df90b0655e |
| JointJetFamily.lean | 1a22e99583909a989db937d936c2332e1dbc809e |
| BundleSupportedVariations.lean | 567e1c4a603ed944e47a091c55a3c175354405c1 |
| CommonElection.lean | f7abb1e736bd2a037a94d7d34d7b351272c02352 |
| Mathlib FDeriv/Comp.lean | c9148360ef7e4d811b131e05f6f34e299f4333da |
| Mathlib FDeriv/Congr.lean | c12096bdcf965e1e87796b566289cc6447cf8927 |
| Reference LEAF_OBLIGATIONS.md | 81ec75f9223a9a8e0a2ba98bc1b976f856e1cd5f |
| NormalEulerComponentReview.md | 4e7078b98a0f7b3deea30d86bc4f9874683042df |
| B01 cancellation HANDOFF.md | f5702515b8beebae21fad43f90d48c7ca37168e6 |

Reference remains original #2's scope. B01's sheet/cancellation reviews and
the original coefficient and stress producers retain their ownership. There is
no unfulfilled B10 public first-jet contract identified by this review and no
registration of T28. The next work must consume the actual geometric inputs;
renaming these generic library steps would not discharge them.

[release-commit]: https://github.com/yang-wc25/global-isometric-embedding-lean/commit/b304a112525dc2d1864477d9b21f3902f4d808f7
[spatial]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Upgrade/Upgrade/SupportedPartialHessianSmooth.lean
[mixed]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Upgrade/Round2/ProbeBridgeIncidenceParameterSmooth.lean
[scalar]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/Incidence/JointJetFamily.lean
[postcomp]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/NewBatch10/FirstJetPostcomposition.lean
[equal]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/NewBatch10/EqualDimRegularZeros.lean
[congr]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Congr.lean
[chain]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/FDeriv/Comp.lean
[sections]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/Stress/BundleSupportedVariations.lean
[reference]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/Reference/LEAF_OBLIGATIONS.md
[common]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/Coefficients/Continuation/CommonElection.lean
[target]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/Foundations/Target.lean
[components]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/NewBatch10/NormalEulerComponentReview.md
[cancel]: https://github.com/yang-wc25/global-isometric-embedding-lean/blob/b304a112525dc2d1864477d9b21f3902f4d808f7/CriticalEmbedding/NewBatch01/StressChartTransport/Logs/reference-zero-cancellation-review-05/HANDOFF.md
