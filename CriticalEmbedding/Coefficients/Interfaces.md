# Boundary between finite data, actual jets, and the stress bundle

This phase-1 proposal specifies the data exchanged with Incidence and Stress. Local finite-dimensional coordinates follow the notation in `BLUEPRINT.md`. The signatures displayed here specify interfaces. The target environment has separately compiled `existsPrincipalPivot`, `eqOfPivotRows` and `sparseFinrankBound` from [Checks/PrincipalPivot.lean](Checks/PrincipalPivot.lean), Git blob `58e64a038d945a184bc5738519049d691f0e1377`. All three report only `propext`, `Classical.choice` and `Quot.sound`. The [reuse check](Checks/Reuse.lean) built successfully in 2,776 Lake jobs. The local Mathlib-only kernel gap and nonzero-column support proofs also passed the combined 2,782-job coefficient check. The actual row inventory, generic election and bundle handoff below remain open. Read TeX lines 842–897 for the raw data, 720–780 for the construction of the actual full-rank table, and 1479–1522 for its first consumer. [Pinned manuscript](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex)

## 1. Formal input from the raw incidence inventory and F04, before G04/G05

The Incidence window supplies finite types of original lines, point stars, master groups, elementary inputs, genuine independent ordinary slots, held names and optional scores. It supplies every physical input coefficient, every enabled/zero/positive replacement pattern, and proofs of distinct private inputs, support and cardinal bounds. A master primary `u+v` expands in its two public inputs. Every shift on an old point star uses the same elementary point input. A positive fallback contributes an independent first at fixed value, using the formula `F dρ + ρ dF`, while at a zero of the smooth nonnegative cutoff its differential is zero. C01 uses these recipes *before* there is a chosen material map or held kernel.

In a given pattern `v` is the number of actual elementary names, `b` is the number of retained named readings, and `d i x` is the coefficient of elementary input `x` in the formal covector of row `i`. These coordinate operations suffice for the core C01 exchange.

```lean
variable {K : Type*} [Field K] {a b v : ℕ}

def formalCoefficients (d : Fin b → Fin v → K) (c : Fin b → K) :
    Matrix (Fin v) (Fin v) K :=
  fun x y => ∑ i, c i * d i x * d i y

def sampledCoefficients (P : Matrix (Fin a) (Fin v) K)
    (D : Matrix (Fin v) (Fin v) K) : Matrix (Fin a) (Fin a) K :=
  P * D * P.transpose
```

The first contract is injectivity of `formalCoefficients d` for the named unchanged special rows and permitted optional line diagonals. A separate, larger coefficient space permits arbitrary indicated public two-by-two blocks for upper bounds only. Sparse support is required for both spaces. Complexification must commute with these formulas termwise. In particular the sample uses transpose on both scalar fields. Redundant copies of a derived covector or independent copies of a shared input change the bad loci.

## 2. C02 to C03, and C03 back to the full-rank construction

For each `n` on one absolute tail, C02 produces a common nonempty real open set of numerical coefficients. To descend a complex generic open, retain a real-defined algebraic exceptional locus of smaller dimension, or first descend the real-defined joint incidence and specialize it in the real parameter space. Euclidean openness and density in complex space alone do not guarantee any real parameter. For each numerical tuple in this set it bounds the bad **raw** fibers of the permitted tests. The bounded-rank argument uses restricted small-list surjectivity at fixed numerical data. The large-rank argument first varies numerical data jointly with raw data, eliminates witnesses and moving planes, and specializes back to a common open class. This last implication requires a genuine generic-fiber dimension theorem for the defined incidences. A jointly submersive map can have individual numerical fibers on which none of the relevant raw firsts vary. [TeX 976–1083](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L976-L1083)

The real fixed-plane test starts at formal rank 3 and permits at most `3*n` added ordinary isolates. The complex test starts at formal rank 17, covers *every* complex material plane of dimensions `n-2` and `n-1`, and allows the larger reserve of `⌈2 n^(3/2)⌉` independent isolates. The real affine test carries the actual fixed metric under congruence. For fixed numerical coefficients, a material change of basis on all raw covectors identifies the bad fibers for two specified real planes of the same dimension. For the affine test, transport the positive metric by the same congruence. Verify this equivariance for every raw recipe, then impose the countable chart-plane menu at the subsequent smooth stage; one cannot take a countable intersection of dense open sets and infer a nonempty open set for integer selection.

C03 chooses integer rows of the original common torus and one denominator per master, preserving the elected class via its explicit diagonal rescaling and transport of shifts. It next chooses actual smooth scalar fields with the required independent/linked first jets, then admissible buffered supports and continuous detector coefficients. A chart menu is countable, the label and deletion families are finite at each dimension, and integer selection precedes the real Fubini step. The arithmetic part should expose both of the following conclusions on a single array. The first is about distinct torus marks and the second about nonzero real tangent directions.

```lean
abbrev TorusMark (p : ℕ) := Fin p → AddCircle (2 * Real.pi)

def characterValue {p : ℕ} (b : Fin p → ℤ) (θ : TorusMark p) :
    AddCircle (2 * Real.pi) := ∑ j, b j • θ j

def tangentReading {p : ℕ} (b : Fin p → ℤ) (v : Fin p → ℝ) : ℝ :=
  ∑ j, (b j : ℝ) * v j
```

* Distinct `θ, θ'` have at least `⌊7n/5⌋` labels with `characterValue (b i) θ ≠ characterValue (b i) θ'`.
* Each `v ≠ 0` has at least `4*n - p + 1` labels with `tangentReading (b i) v ≠ 0`.

C03 returns the sparse exclusions, actual smooth genericity and complementary-register tests to the code argument. Incidence uses them to construct the *same* `q` held rows on every spatial/pulse/angle mark. This split resolves the apparent backward edge from 738–774 to 899–1248. In particular, an assumption that the final held map is already an epimorphism cannot enter C01 or the preliminary C02/C03 tests. [Full rank of held rows](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L738-L780)

## 3. Bundle inputs and outputs at the actual mark

The common mark is `z = (x,d,θ) ∈ M × I × TorusMark p`. At this mark the actual held operator has domain the real symmetric contravariant tensors at `x` and codomain `Fin q → ℝ`. The proof at 768–780 gives surjectivity for every mark and the induced rank `w = 2*n - 1`. Choose `W z` as its actual kernel. A stress `Q ∈ W z` acts bilinearly on `T_x^*M`. The `i`-th optional functional on this kernel must evaluate to `m_i(z) * Q (α_i x) (α_i x)` in the actual metric bundle. Orientability, a global frame, or a chosen nonzero stress section are unnecessary. The coupling changes the same held map and the kernel by small continuous transport, subject to the stated quantitative margins.

For the complex test write `Q` in a material basis as a symmetric matrix and use `Q.mulVec u = 0` for radical membership. The one-direction output is `dim W_u ≤ n-1+C*S` for `u ≠ 0`. The two-direction output is `dim (W_u ∩ W_v) ≤ C*S` for linearly independent `u,v`. Both dimensions are over `ℂ` and `C` is absolute. C04 also supplies at least `⌊n/8⌋` positive and negative directions in each nonzero **real** stress, a lower bound of `⌊.97 n⌋` on the rank of each nonzero complex stress, and the strict basic-image restriction rank bound `rank(Q|U) > .9 dim U` for each prescribed image. Choosing one distinct basis at each point suffices for the coordinate tests only after proving invariance under basis change. A uniform perturbation step for changing-rank basic images needs a separate proof, as recorded in `AUDIT.md`.

## 4. C05 to S01, fixed labels across moving fibers

For a fixed label list of size `k₁ = ⌈31n/10⌉` the lower bound permits one common `κ > 0` over all such lists and all marks. It applies to a moving fiber and to masks that can vanish. Here is the output proposition with its parameter order and fiber norms made explicit.

```lean
def FixedListGramFloor {Z : Type*} {L : Type*} [Fintype L]
    (W : Z → Type*) [∀ z, NormedAddCommGroup (W z)]
    (score : ∀ z, L → W z → ℝ) (k : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (A : Finset L), A.card = k →
    ∀ (z : Z) (Q : W z), κ * ‖Q‖ ^ 2 ≤ ∑ i ∈ A, (score z i Q) ^ 2
```

Here each actual `score z i` must separately be exhibited as a continuous linear functional, varying smoothly on the appropriate bundle, and identified with the masked square above. The uniform norm is chosen from a smooth Euclidean bundle metric. The proposition itself does not enforce those identifications. On each fixed ambient tensor chart use the proved [compactKernelGap](Checks/CompactKernelGap.lean), Git blob `1535f74062843d944c3379addfaa0cf508cd2320`. Take `B` as the held operator and `G` as the sum of the normal operators of the actual masked scores on the fixed label list. Identify `inner ℝ v (G x v)` with the sum of squared scores, verify both operators are continuous on the compact chart piece, and prove detection on nonzero `ker (B x)` vectors. The lemma gives a positive uniform lower bound via the closed unit-kernel incidence, allowing any changes of kernel rank. The combined build checked its proof with exactly `propext`, `Classical.choice` and `Quot.sound`. Equivalently index a fixed ambient score family by the disjoint sum of all held labels and the chosen optional labels. For the optional branch use the actual ambient masked square as a continuous linear functional before restriction. The distinguished formula for the physical reading supplies this ambient extension. Require operator-norm continuity of both branches on the compact chart piece. Apply `JanetCartan.DetectorGram.exists_uniform_weightedGram_lower_bound` on that fixed Euclidean space with external weights identically one. Detection means their common kernel is zero. On `ker B(x)` all held terms vanish, leaving exactly the required inequality. A finite compact chart cover and the norm comparison to the chosen bundle metric give the global floor. This particular bound requires no local trivialization of `ker B`. Prove pointwise positivity using a surviving `k₀ = ⌈123n/40⌉` sublist at each mark. This sublist can change at every mark; no continuous choice of sublist is needed. Since `k₁ - D₀ ≥ k₀` on an absolute tail, every fixed list qualifies. Empty bases and empty unit spheres have vacuous lower bounds. This argument works without dividing by masks or postulating a trivialization of `W`.

For a shorter named set of size `l ≤ k₁`, complete it to a `k₁`-set, intersect kernels of at most `k₁-l` new functionals, and obtain a subspace of dimension at least `w - (k₁-l)` on which the original lower bound holds. The rank conclusion for distinguishing labels at two different angles is on the **second** fiber. A bound on the pairwise separation of their Riesz vectors would fail as the marks coalesce. The open lower bound must survive simultaneous transport of the actual held kernel and scores when the coupling becomes positive. [TeX 1437–1475](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1437-L1475)

`FixedListGramFloor` gives `Detects` and hence spanning for each fixed list in the real dual fiber by finite dimension. Together with the two character tests and the smooth actual held epimorphism, these are exactly the coefficient data used in the statement of S01. No S01 epimorphism, reference height, global solution map, or analytic convergence witness is assumed in their production. [S01 input](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L1479-L1491)
