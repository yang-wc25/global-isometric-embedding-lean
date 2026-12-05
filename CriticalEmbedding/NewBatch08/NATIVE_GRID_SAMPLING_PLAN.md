# The same finite intensity on an actual single-grid diagonal

This separately registered root-owned consumer will live in
`FiniteGuardedGridDiagonal.lean`, with its query/consumer added to the
existing `NativeGridCountingChecks.lean`. The three G1–G3 producers in
`NativeGridCounting.lean` keep their existing statement and proof scope.

## Exact endpoint before implementation

```lean
theorem finite_guarded_nativeGrid_metric_diagonal_jet_le
    {n : ℕ} {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d ell m Z Aq B0 : ℝ} (hd : 0 < d) (hell : 0 < ell)
    (hsmall : d / ell ≤ 1) (hm : 0 < m)
    (hZ : 0 ≤ Z) (hAq : 0 ≤ Aq) (hB0 : 0 ≤ B0)
    (o x u v : EuclideanSpace ℝ (Fin n)) (a : {s : ℝ // 0 < s}) (had : (a:ℝ) ≤ d)
    (L : Finset κ) (J : Finset (Fin n → ℤ)) (bucket : κ → Fin n → ℤ)
    (hmap : ∀ i ∈ L, bucket i ∈ J) (f : κ → 𝓢(EuclideanSpace ℝ (Fin n), V))
    (I : Finset ι) (degree : ι → ℕ) (S : (Fin n → ℤ) → Set (EuclideanSpace ℝ (Fin n)))
    (ζ Q e0 : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : (Fin n → ℤ) → ι → EuclideanSpace ℝ (Fin n) → ℝ) (C : ι → ℝ)
    (hdegree : ∀ a ∈ I, 1 ≤ degree a)
    (hsite : ∀ i ∈ L, nativeGridCenter o a (bucket i) ∈ S (bucket i))
    (hplateau0 : ∀ b ∈ J, ∀ y ∈ S b, e0 b y ≠ 0 → ζ b y = 1)
    (hplateauR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b, r b a y ≠ 0 → ζ b y = 1)
    (hbase : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), m ≤ Q b y + e0 b y)
    (hpriceR : ∀ b ∈ J, ∀ a ∈ I, ∀ y ∈ S b ∩ tsupport (ζ b),
      ell^degree a * |r b a y| ≤ C a)
    (hbudget : (d/ell) * ∑ a ∈ I, C a ≤ m/2)
    (hζ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |ζ b y| ≤ Z)
    (hQ : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |Q b y| ≤ Aq)
    (h0 : ∀ b ∈ J, ∀ y ∈ S b ∩ tsupport (ζ b), |e0 b y| ≤ B0)
    (angularWeight : κ → ℝ) (hweight₀ : ∀ i ∈ L, 0 ≤ angularWeight i)
    (hfiber : ∀ b ∈ J, ∑ i ∈ L.filter (fun i ↦ bucket i = b), angularWeight i ≤ 1)
    (K k : ℕ) (hnK : n < K) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpriceK : ∀ i ∈ L, schwartzPacketPrice K (k+1) (f i) ≤ A)
    (hprice0 : ∀ i ∈ L, schwartzPacketPrice 0 (k+1) (f i) ≤ B) :
    d^k * ‖iteratedFDeriv ℝ k (fun y ↦ ∑ i ∈ L, nativeMetricPairOn Set.univ
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (nativeGridCenter o a (bucket i))) (angularWeight i) •
        centeredPosition d (nativeGridCenter o a (bucket i)) (f i))
      (sampledPacketCoefficient (((a:ℝ)/d)^n)
        (guardedIntensity (ζ (bucket i)) (Q (bucket i))
          (finiteInnerCorrection I degree d (e0 (bucket i)) (r (bucket i)))
          (nativeGridCenter o a (bucket i))) (angularWeight i) •
        centeredPosition d (nativeGridCenter o a (bucket i)) (f i))
      u v y) x‖ ≤ (2*(5:ℝ)^n) * 2^k * (Z^2*Aq + B0 + m/2) * (A*B) * (‖u‖*‖v‖)
```

## Proof edge and scope

Use `nativeGrid_packet_shell_count o x a hd had J` once, preserving its
same observer, translation, spacing, width and finite set. Apply the
already strictly checked
`finite_guarded_sampled_metric_diagonal_jet_le_of_bucket_counts` with
`p = nativeGridCenter o a`, `mass = (a/d)^n`, and `M = 5^n`.
Its raw finite correction, selected-site membership, angular fibers,
profile prices and actual native self-pair sums remain unchanged. The
new geometric producer removes the free shell and population hypotheses;
there is no fresh product-rule, square-root or finite-sum proof here.

J contains distinct integer indices of one actual translated grid.
Several angular labels may share one such index with total angular weight
at most one. Different co-located windows are not merged into that same
normalization; an atlas/window family needs its own multiplicity or a
partition of these single-grid applications. The theorem is a one-mass
self-diagonal bound. It does not identify the phase-neutral mean or price
the full Gram of a sum as a single diagonal. Actual signed coefficient
production, coordinate transport, geometric normalized rows and the global
finite response remain with the original owners.

The same finite intensity is evaluated at each fixed site before observing
derivatives. This consumer requires no observation derivatives of that
site scalar and no hypothetical upper bound on its assembled intensity.
No new source has been compiled when this signature is frozen.
