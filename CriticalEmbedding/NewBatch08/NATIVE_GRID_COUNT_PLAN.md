# Actual local grid counts for the packet shell estimates

This root-owned continuation is planned before implementation. It consumes
the original `Convergence.Smoothing.nativeGridCenter` without redefining
the translated lattice, its native charts, or its partition. The three
production declarations belong to `NativeGridCounting.lean`; the same
independent reviewer owns `NativeGridCountingChecks.lean`.

## Source and ownership

The pinned manuscript uses spacing `a = d * h^δ` at TeX 2801 and spatial
mass `h^(n*δ)` in the squared sampled amplitude and lattice sum at
2984 and 3086. Thus `(a/d)^n` is the local spatial cell mass. The result
below is uniform over every finite subset of one actual translated grid.

Original `Convergence/Smoothing/NativeGridOverlap.lean` already constructs
the actual grid-centered charts and proves the topological support
multiplicity of its smooth partition. Its private integer offset lemma
only treats a unit coordinate interval. It does not provide arbitrary
radius ball counts or the decaying packet sum. These new leaves leave
that original cover/partition construction and all atlas transport with
its owner. No global atlas/window count is inferred from a single grid.

The root reviewed 270 Issue comments through 7443319215, and the independent
review confirmed no exact ball-count or decaying-grid-count claim. The
current source main is `76851e705cadfebd76bd49e13e9984aedb412afc`.
The pinned Mathlib APIs are `PiLp.norm_apply_le`, `Int.card_Icc`, the
floor/ceiling order lemmas, `Fintype.piFinset` and its cardinal formula,
and `exists_nat_pow_near`. The weighted finite sum is the already
published `packetWeight_shell_sum_le_twice`.

## G1. Count actual grid labels in an arbitrary Euclidean ball

```lean
theorem nativeGrid_ball_card_le {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    (S : Finset (Fin n → ℤ)) {R : ℝ} (hR : 0 ≤ R) :
    ((S.filter (fun m ↦ ‖x - nativeGridCenter o a m‖ ≤ R)).card : ℝ) ≤
      (2*R/(a:ℝ) + 1)^n
```

Each selected integer coordinate lies in the literal interval from
`ceil((x_i-o_i-R)/a)` to `floor((x_i-o_i+R)/a)`. The coordinate bound
uses the Euclidean norm, followed by the existing finite Pi-box count.
Each interval contains at most `2R/a+1` integers. The statement allows
`R=0`, an empty selected set, dimension zero and arbitrary translation.
It counts distinct lattice indices, as recorded by the finite set.

## G2. Produce one actual dyadic shell assignment and its normalized count

```lean
theorem nativeGrid_packet_shell_count {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) :
    ∃ shell : (Fin n → ℤ) → ℕ,
      (∀ m, (2:ℝ)^shell m ≤ packetWeight d x (nativeGridCenter o a m) ∧
        packetWeight d x (nativeGridCenter o a m) < (2:ℝ)^(shell m+1)) ∧
      ∀ j : ℕ, ((a:ℝ)/d)^n * ((S.filter (fun m ↦ shell m = j)).card : ℝ) ≤
        (5:ℝ)^n * ((2:ℝ)^n)^j
```

`one_le_packetWeight` and `exists_nat_pow_near` select the same shell
used in both bounds. In shell j the center lies in the ball of radius
`d*2^(j+1)`. G1 followed by `a/d ≤ 1` gives the displayed constant.
Neither a desired counting bound nor a maximum truncation radius is an
input. A finer constant is unnecessary for this bridge.

## G3. Consume the existing packet shell summation

```lean
theorem nativeGrid_packet_sum_le {n : ℕ}
    (o x : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) (K : ℕ) (hnK : n < K) :
    ((a:ℝ)/d)^n * (∑ m ∈ S, 1 / packetWeight d x (nativeGridCenter o a m)^K) ≤
      2 * (5:ℝ)^n
```

This is a direct use of G2 and the published finite shell sum, preserving
the original spatial mass. In a complete two-family Gram there are two
such masses; this local count does not turn that estimate into a diagonal.
Repeated windows at the same physical grid point are different buckets
and require their actual multiplicities or angular weights separately.
The hypothesis `a ≤ d` is retained: a single centered grid point already
prevents a dimension-only normalized bound when `a/d` is unbounded.

## Dependency and review order

`nativeGridCenter + integer intervals + finite Pi cardinality → G1`;
`G1 + actual dyadic shells → G2`; `G2 + packetWeight_shell_sum_le_twice → G3`.
The independent entry will check all three public declarations, exact
signatures, the zero-dimensional grid, the empty finite set and the
necessary normalization hypothesis. No new proof has been compiled when
this plan is written.
