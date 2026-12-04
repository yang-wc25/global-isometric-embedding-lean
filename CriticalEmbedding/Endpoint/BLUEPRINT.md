# Endpoint proof blueprint

Window 10, phase 1. The Lean snapshot used for this design is `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`. The geometric source is `yang-wc25/global-isometric-embedding` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, file `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Line 22 states the goal. Line 3720 contains the entire dimension conclusion. Lines 3722–3723 start the bibliography. The graph at this snapshot has `frozen=false`. The limiting sequence and its height reserves remain design specifications. The three geometric packaging lemmas in [InterfaceChecks.lean](InterfaceChecks.lean) have compiled against the draft target. Their hypotheses expose the required upstream evidence. See [the proof analysis](PROOF_ANALYSIS.md) for the arithmetic checks.

## The two outputs consumed by the endpoint

1. An arithmetic theorem about natural dimensions gives a single tail on which the full list of hypotheses for the construction holds. Each predicate refers only to the dimension, fixed numerical choices such as corank 96, and bounds already shown to be absolute. Uniformity includes the growing number of possible finite layouts at dimension $n$.
2. At a fixed such dimension, for each admissible $M$ and each prescribed $g$, the construction produces one physical sequence, with a common smooth limit, first derivative limit, original residual tending to zero, and a retained separating height for that limit. Installation, correction and convergence must use the same $g$, reference, physical scale, projections and ambient space.

The complete arithmetic inventory and the geometric producer both require upstream proofs. The isolated core module already proves the four-point and group charges for $n\ge30000$, the two Schur fees under a joint loss budget, a one-hundredth upper bound on the dyadic pencil dimension for $n\ge2^{40}$, and the finite-list rule. The maximum operation needs only the first statement's individual tail bounds. It cannot produce the second statement.

## Finer proposed graph

These identifiers are local to the blueprint. The public DAG currently labels these responsibilities E01–E03. Numerical and geometric dependencies have different quantifier orders, so the dimension-only part has no need to depend on a particular instance of L05.

| Piece | Mathematical output and Lean type shape | Predecessors | Fixed TeX lines |
|---|---|---|---|
| E01.1 | Exact ambient arithmetic for eligible $n$, including available height slots. Natural-number subtractions use $n\ge 7$. Target is `E (criticalDim n)`. | F01, R02–R04 | 35, 46–52, 58–70 |
| E01.2 | Global arithmetic predicates on $n$ for the incident graph, programs, common deletion bound, rank strata, code, separation of angles and common score span. Each family of tests at $n$ uses a bound **uniform over that family**. | G01–G05, C01–C05 | 347–365, 409–444, 456–487, 577–625, 638–703, 720–841, 852–897, 968–1105, 1121–1197, 1250–1476 |
| E01.3 | Arithmetic requirements for the actual surjection on the moving stress bundle, including all marking costs at two angles. | C04, C05, S01–S04 | 1481–1494, 1497–1520, 1533–1546, 1550–1562 |
| E01.4 | Absolute logarithmic bound for the real pencil test dimension and the tail supporting definite slices. The high-corank existence and regularity conclusions are separate consequences in P02/P03. | P01–P03, C04 for rank and inertia | 1567–1575, 1581–1586, 1619–1634, 1865–1911, 1916–1923 |
| E01.5 | Uniform lower bounds on the two Schur counts, the separate four-point failure count, group selection and the final $3916G$ count. | C04, C05, S01, P01–P04 | 1588–1617, 1916–1923, 1941–1952 |
| E01.6 | Finite conjunction of dimension-only predicates on an absolute integer tail. Interface shape `∃ N : ℕ, ∀ n, N ≤ n → ∀ i, conditions i n` with a fixed finite index type. | E01.1–5, upstream coverage for the construction, including P04 | 37, 1473–1476, 1968–1984, 3720 |
| E02.1 | At fixed $n,M,g$, install the actual graph and both quantitative height reserves, then supply the finite correction estimate on each admitted comparison. The witnesses and estimates share the same reference and scales. | F02–F04, R01–R04, G/C/S/P, I01–I04, Q01–Q04 | 236–239, 317–336, 2143–2308, 2519–2614, 3294–3376 |
| E02.2 | One sequence of actual iterates and one function $F_{\infty}$ receiving physical convergence in every finite order. Includes $C^1$ convergence for that limit and `ContMDiff … ∞ F∞`. | L01–L04, E02.1 | 3457–3516, 3520–3529, 3563–3587, 3591–3660, 3662–3676 |
| E02.3 | Equality of bilinear forms `GlobalEmbedding.Paper.inducedMetric … F∞ = fun x => (g.inner x).toLinearMap₁₂`. Use the original tensor residual and convergence of derivatives of that same sequence. | E02.2, F02–F04, L05 | 25, 3520–3529, 3610–3614, 3670–3686 |
| E02.4 | `∀ x, Function.Injective (mfderiv … F∞ x)`. Evaluating the equality on $(v,v)$ in a derivative kernel gives $g_x(v,v)=0$, hence $v=0$ by positive definiteness. | E02.3, F02, F03 | 22, 3673–3676 |
| E02.5 | `Function.Injective F∞` on the whole domain. A fixed coordinate projection of that same map has a lower chord bound on components; a strictly positive separation across distinct components is needed only when such pairs exist. | R01, R03, I02, L04, L05 | 218–231, 327–336, 2241, 2266, 2303–2307, 3347–3349, 3457–3463, 3688–3712 |
| E02.6 | `IsEmbedding F∞` by compactness, continuity of the smooth limit, and Hausdorff Euclidean target. Pack E02.2–5 using this single witness into `PrescribedMetricAt.{u} n`. | F01–F03, E02.2–5 | 20–25, 3711–3715 |
| E02.7 | For `IsEmpty M`, use the unique map $M\to E(s_n)$. Smoothness and both pointwise conditions follow vacuously; the continuous injection is an embedding. The construction for a nonempty source can be kept in that branch. | F02–F03; E02.6's topological lemma | 50–52, 3711–3714 |
| E03 | Actual source compilation, whole build, public entry-point compilation and axiom audit of the resulting theorem. | E01.6, completed E02, frozen interfaces and actual imports | Public signature at 22, conclusion at 3720 |

See [the numerical and proof analysis](PROOF_ANALYSIS.md) for the inequalities, an explicit failure of a weaker quantifier pattern, and exact unresolved edges.

## Lean integration boundary

`CriticalEmbedding/Foundations/Target.lean` gives the current spelling of the target (universe `u` on the manifold, ambient `EuclideanSpace ℝ (Fin (criticalDim n))`). Quantify over `g` before producing `F`. For fixed `n,M,g`, the final proof must return the conjunction in that file, including pointwise differential injectivity. A separately produced embedding $b$ demonstrates injectivity of $F_{\infty}$ only via the proved quantitative estimates for the corresponding height coordinate.

The isolated arithmetic interface takes a finite list `checks : List (Nat → Prop)`. The following excerpt states its shape. The implemented helper and its proof are in [DimensionChecks.lean](DimensionChecks.lean).

```lean
def OnTail (P : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → P n

-- Type of the finite-list implication
-- (∀ P ∈ checks, OnTail P) → OnTail (fun n => ∀ P ∈ checks, P n)
```

Induct on the list, use 0 for the empty list, and use `max N₁ N₂` for the cons case. Derive the two lower bounds by transitivity. Each input tail must be established by the relevant arithmetic proof. The agreed list and all such proofs should live outside any declaration depending on a manifold or a universe. The fixed-dimension constructor can then consume their pointwise conjunction, introduce $M,g$, and follow the actual construction. This outer witness makes explicit that the same threshold works across source universes even though the current public Lean proposition is universe-polymorphic.

## Verification points

For E01, compile the concrete pure-arithmetic declarations under the agreed import path. Check that all special constants have actual dimension-only definitions or proved absolute bounds and that the parameter index set of the final maximum is independent of $n$. For E02, the implemented `injective_mfderiv_of_prescribedMetric`, `sameMap_conclusion` and `exists_witness_of_isEmpty` have compiled. They cover E02.4, the packaging in E02.6 and the empty case E02.7. The infinite-sequence producer with the hypotheses needed to invoke that packaging remains open. For E03 the required commands include `lake build`, `lake env lean <public-theorem-entry>.lean`, and a compiled audit importing this entry and running `#print axioms <proved theorem>`. Record command, toolchain, manifest, exact source revision, exit status and log. The bracketed names must be replaced by real declarations/files from a frozen implementation.
