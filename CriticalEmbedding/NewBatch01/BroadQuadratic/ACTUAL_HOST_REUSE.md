# AH40 actual-host reuse map

Status: source-level application handoff. The AH40 public theorem and its one anonymous consumer remain uncompiled candidates in `Logs/ah40-draft-01/`; this document does not assert native closure or construct the actual geometric inputs. Scope remains Issue 1 claim 7458518432: one public theorem and one anonymous consumer under `CriticalEmbedding/NewBatch01/BroadQuadratic/`.

Source snapshot: target main `4b43bf5e17bad031dba8bbac4737139e5252b038`; paper commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. Exact source identities and the limited read set are recorded with this handoff. The underlying direction-to-coefficient argument is already in B03's [Schur jet handoff](../../CompactParametrix/SCHUR_JET_REUSE_HANDOFF.md), lines 16–24.

## 1. Reuse the existing estimates without another wrapper

| Existing declaration | Data passed to AH40 | Input still supplied by the actual construction |
|---|---|---|
| `exists_persistent_gram_unit_mixedStress_sublevel_bound` in [AH17](../FamilySublevel/Gram.lean) | For the same second-host `σ`, fixed `e₂`, Gram family `G`, compact `K₂`, compact material set `T` and fixed Haar measure `μ₂`, its `C, ε, N` and unit-coefficient bound are exactly the AH40 `hunit`. | Joint smoothness, positivity and smooth coordinate coefficients of `G`, analytic reference slices, and a nonzero germ for every nonzero physical quadratic. |
| `exists_reference_family_gram_unit_sublevel_guard` in [AH19](../ReferenceSublevel/Gram.lean) | When a reference equation must first produce the host, retain its single output `ψ`, its positive-radius compact closed ball `K₂`, and its material neighborhood. The unit-coefficient estimate uses these same witnesses. | The actual reference residual, root/left-readout germs, the onto environment differential, the dimension equality, the quadratic germs and the Gram-family inputs. A second independent existential call cannot identify its output host with the first one. |
| `contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings` in [AH21](../GramCoefficients/FiniteReadings.lean) | Finite axis and distinct two-axis-sum readings give smooth coefficients in a fixed linear coordinate map; compose with the material projection for AH17. | The readings must belong to the actual `G(p)`; this criterion does not give positive definiteness or the common compact material class. |
| `exists_uniform_preimage_bound_of_compact_marks` in [Stress](../../Stress/QuantitativeKernelSurjectivity.lean) | For a continuous operator family onto at all reference marks, obtain one `L > 0` and one material-neighborhood certificate before choosing the mark and target. For target `I₂`, get a pointwise preimage of norm at most `L * ‖I₂‖`. | Identify the actual ambient Schur differential and its physical coordinate map. Prove its continuity and reference surjectivity. The theorem does not manufacture the determinant Hessian identity. |

These are source/type matches, not fresh kernel runs. AH17/AH19 quantify over every norm-one physical quadratic after choosing the constants, so a first-host mark may index the tested quadratic without adding that mark as a new material parameter. The fixed-row kernel statements in those interfaces identify the supplied fixed row only; a moving physical residual still needs its actual identification.

## 2. The Schur preimage is an ambient direction

Let the first compact mark `k ∈ K₁` choose the physical anchor `u = ν₁(p,k)`. At fixed material `p`, write the actual full determinant in one whole stress frame as `p_z = κ * det S`, with `S(p,u) = 0`. The full two-jet identity required from P05.02.a is

`D²p_z(u)[v,v] = 2 * κ(p,u) * det(DξS(p,u) v)`.

The domain of the operator used for the preimage is an ambient variation space. It can be the physical covector space itself. If ambient coordinates are used, put `F(p,k) = DξS(p,u) ∘ Jamb(p,k)`, where `Jamb` is the actual derivative of that environment chart at the same physical anchor. Apply the existing uniform-preimage theorem with `K₁` as its compact mark type and this environment variation space as its source. Its target is the fixed coordinate space of two-by-two matrices; the source need not be finite dimensional or complete.

If `F(p,k) w = I₂`, the physical witness is `v = Jamb(p,k) w`. A common bound `‖Jamb(p,k)‖ ≤ C_J`, with `C_J ≥ 0`, gives `‖v‖ ≤ C_J * L * ‖I₂‖`. For example, `M = (1 + C_J) * L * (1 + ‖I₂‖)` is a strictly positive permissible bound in the same fixed physical norm. No special matrix-norm convention such as `‖I₂‖ = √2` is assumed.

`Jamb` is not the tangent map of the constrained first host. When `S(p,ν₁(p,z)) = 0` throughout an open neighborhood of the mark, differentiability and the chain rule give `DξS(p,u) ∘ D_zν₁(p,k) = 0`. Such tangent directions cannot map to `I₂`. At a boundary of a compact guard, use its open host extension; a single-point zero alone does not imply this derivative identity. The distinction is visible in AH19: its onto derivative is in the full environment variable, while its output `ψ` parametrizes the residual zero set.

For an actual unnormalized affine environment chart `θ ↦ e₁(1,θ)`, the physical derivative is `w ↦ e₁(0,w)`. A Gram-normalized anchor requires the derivative of its normalized environment expression, or a proved homogeneous change-of-anchor identity. In particular, for a positive factor `a`, homogeneity gives `D²p_z(aξ) = a^(n-2) D²p_z(ξ)` when `n ≥ 2`. The uniform scale and frame factors must be included in the bound at the anchor actually sampled. The first anchor itself is also not a positive witness: `D²p_z(u)[u,u] = n(n-1)p_z(u) = 0`.

After the actual identity and a common `|κ(p,u)| ≥ a₀ > 0` have been provided, the full Hessian diagonal `H_u(v) = D²p_z(u)[v,v]` has witness bound `b_H = 2a₀`. The half-Hessian `Q_u = H_u/2` has bound `b_Q = a₀`. Neither witness must belong to either host, and no continuous or measurable selection of these preimages is required by AH40.

## 3. Keep the two hosts, metric family, and measure identical to the application

Use one physical covector space for both hosts and for the full determinant; AH40 prices its coefficient norm through the fixed second-host coordinate equivalence `e₂`. The witness used to lower-bound `Q_u` comes from the first anchor. The integration variable remains the independent second-host value `u′ = ν₂(p,z′)`; it is not identified with the witness or the first anchor.

The material sets supplied to the two host interfaces must actually contain the same comparison records. One may use continuous record maps from a common compact parameter set into different host parameter spaces, with their images proved to lie in the appropriate validity neighborhoods. Intersecting two open neighborhoods in a possibly infinite-dimensional Banach parameter space does not produce a compact neighborhood. The actual common compact records, or an alternative proved uniform certificate, must be supplied.

For changing comparisons `bar F_h`, taking a new AH38 existential estimate separately for each induced metric only gives constants depending on `h`. AH17/AH19 instead accept one family `G(p)` before their uniform quantifiers. In fixed physical coordinates, if a common record reads the true first array `D₁(p) = d bar F`, its cometric has the form `G(p)(ζ) = ζᵀ (D₁(p)ᵀ D₁(p))⁻¹ ζ`. The actual full-column-rank open domain, equality with the induced cometric, coefficient regularity and common compact coverage must be proved. This `D₁` is not the paper's `J = d bar F * bar g⁻¹`, and the positive strength multiplier `A` is not the Gram matrix.

Retain one actual `ψ/σ`, `e₂`, `K₂` and fixed Haar measure `μ₂` while obtaining `C, ε, N`. A sampling law with density, a restriction to a physical stratum and independence of labels still require the Q02.04/B07 identifications. Arbitrary rescaling of the Haar measure with `h` is not covered by fixing one estimate.

## 4. Keep wavelength factors outside the uniform quadratic floor

AH40 sets `L₂ = χ ∘ e₂⁻¹`, `m = b / (((1 + ‖L₂‖) * M)^2)` and `s = 1/N`. Its bound is `C * m^(-s) * t^s` for `0 < t < m * ε`. The constants are positive before choosing a particular admissible `Q_u` or the small scale.

If one first uses the full-Hessian witness, replacing `H_u` by `Q_u = H_u/2` gives exactly `m_Q = m_H/2`, coefficient `2^s * C * m_H^(-s)`, and cutoff `m_H * ε/2`; the exponent is unchanged. In paper lines 2861–2889, the radial coefficient is `c₁^(n-2) c₂² Q_u(u′)`. Apply AH40 to the unweighted `Q_u`. The wavelength factor can depend on `h`, so it cannot be hidden in a supposedly fixed `b`.

With `ρ ≤ |c_i|` and `n ≥ 2`, the factor has modulus at least `ρ^n`. This is the same factor appearing in the radial interpolation upper bound and cancels at that later step. For `t = h^(η/2)` the angular exponent is `sη/2` and the radial area exponent is `η/(4n)`, after the actual coefficient and density identifications. For a fixed positive grade `η`, a sufficient strict angular cutoff is `0 < h ≤ (min(1, m*ε)/2)^(2/η)`. Later grades may receive later entry thresholds; no assertion that one initial scale satisfies infinitely many future thresholds is needed.

The finite-menu combination of exponents and the absolute dimension-quantifier order are already recorded in [EXPONENT_REUSE.md](../NativeOrdinaryFamily/EXPONENT_REUSE.md). This handoff adds no dimension restriction and does not claim an upper bound on `N` depending only on `n`.

## 5. Responsibilities and a checked non-match

Original #6 retains P05.02.a,d: the actual full determinant two-jet, environment Schur differential, frame identities and common uniform guards. Original #7 must place installed and smoothed comparisons inside that actual material class. Original #8 retains Q02.04: the literal full-polynomial coefficient, buffered continuation and sampling identification; B07 retains C11 and its measure/sublevel interfaces. No new node or ownership transfer is claimed.

B06's existing `PhysicalHessian.lean` and `PhysicalRootHessian.lean` were also read in full. They produce a complex symmetric Gaussian phase interpolant `H` with `H * X = F` and positive imaginary weight, including continuation along the same compatibility root. They are reusable in the Gaussian branch, but their statements contain no real determinant polynomial `p_z` and supply no AH40 directional lower bound. The name “Hessian” alone does not identify these two constructions.

AH40's two candidate headers remain unchanged. The ambient-direction clarification corrects ambiguous application wording, not a premise in those candidates and not a verified defect in the paper. The exact main theorem remains open.
