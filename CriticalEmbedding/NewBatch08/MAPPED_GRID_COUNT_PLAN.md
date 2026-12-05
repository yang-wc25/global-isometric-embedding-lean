# Counting the image of a translated native grid from an arbitrary observer

The proposed root-owned file `CriticalEmbedding/NewBatch08/MappedGridCounting.lean` extends the previously published single-lattice count to an actual mapped patch. The image observer can be any ambient point. The estimates use a lower Lipschitz bound on the selected chart domain to control how many source lattice indices can enter an ambient ball. No map changes are proposed in the original chart or grid modules.

The paper samples translated center grids at TeX 3081–3099 and redistributes weights around two anchors at 3129–3153. The relevant file is `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex` at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`. This proposed result supplies a local population price when a retained grid is read in another coordinate system. The packet weight and spatial cell mass are the same ones consumed by W3 and the finite diagonal.

## Three public interfaces

The module imports `CriticalEmbedding.NewBatch08.NativeGridCounting` and, if the existing import closure requires it, the pinned `Mathlib.Topology.MetricSpace.Antilipschitz`. Open `CriticalEmbedding.Convergence.Smoothing` and the customary real/BigOperators notation inside `CriticalEmbedding.NewBatch08`. In this contract `F` is any real normed additive commutative group in the sense of `[NormedAddCommGroup F]` alone; no scalar action on `F` is required. The lower Lipschitz constant is `C : ℝ≥0`.

```lean
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

theorem mappedNativeGrid_ball_card_le
    (f : EuclideanSpace ℝ (Fin n) → F) (D : Set (EuclideanSpace ℝ (Fin n)))
    (C : ℝ≥0) (hanti : AntilipschitzWith C (D.domRestrict f))
    (o : EuclideanSpace ℝ (Fin n)) (x : F) (a : {s : ℝ // 0 < s})
    (S : Finset (Fin n → ℤ)) (hD : ∀ m ∈ S, nativeGridCenter o a m ∈ D)
    {R : ℝ} (hR : 0 ≤ R) :
    ((S.filter (fun m ↦ ‖x - f (nativeGridCenter o a m)‖ ≤ R)).card : ℝ) ≤
      (4*(C:ℝ)*R/(a:ℝ) + 1)^n

theorem mappedNativeGrid_packet_shell_count
    (f : EuclideanSpace ℝ (Fin n) → F) (D : Set (EuclideanSpace ℝ (Fin n)))
    (C : ℝ≥0) (hanti : AntilipschitzWith C (D.domRestrict f))
    (o : EuclideanSpace ℝ (Fin n)) (x : F) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) (hD : ∀ m ∈ S, nativeGridCenter o a m ∈ D) :
    ∃ shell : (Fin n → ℤ) → ℕ,
      (∀ m, (2:ℝ)^shell m ≤ packetWeight d x (f (nativeGridCenter o a m)) ∧
        packetWeight d x (f (nativeGridCenter o a m)) < (2:ℝ)^(shell m+1)) ∧
      ∀ j : ℕ, ((a:ℝ)/d)^n * ((S.filter (fun m ↦ shell m = j)).card : ℝ) ≤
        (8*(C:ℝ)+1)^n * ((2:ℝ)^n)^j

theorem mappedNativeGrid_packet_sum_le
    (f : EuclideanSpace ℝ (Fin n) → F) (D : Set (EuclideanSpace ℝ (Fin n)))
    (C : ℝ≥0) (hanti : AntilipschitzWith C (D.domRestrict f))
    (o : EuclideanSpace ℝ (Fin n)) (x : F) (a : {s : ℝ // 0 < s})
    {d : ℝ} (hd : 0 < d) (had : (a:ℝ) ≤ d)
    (S : Finset (Fin n → ℤ)) (hD : ∀ m ∈ S, nativeGridCenter o a m ∈ D)
    (K : ℕ) (hnK : n < K) :
    ((a:ℝ)/d)^n * (∑ m ∈ S, 1 / packetWeight d x (f (nativeGridCenter o a m))^K) ≤
      2 * (8*(C:ℝ)+1)^n
```

Here `D.domRestrict f` maps the subtype of this same source patch into `F`. `hD` is required only of selected integer labels. Claims about shell membership of all indices use just the globally defined packet weight attached to `f`. Only selected labels contribute to the cardinal estimate. A chart given by a total ambient extension is used on its genuine domain `D` for every anti-Lipschitz comparison.

## Proof and constants

1. Let `A` be the finite source indices whose images lie in the closed radius-`R` ball at `x`. If `A` is empty, the cardinality is zero. Otherwise choose an actual index `m₀ ∈ A`. For `m ∈ A`, both `z₀ = nativeGridCenter o a m₀` and `z = nativeGridCenter o a m` belong to `D`. `hanti.le_mul_dist ⟨z₀,...⟩ ⟨z,...⟩` and the ambient triangle inequality at `x` give `‖z₀-z‖ ≤ C*(R+R)`. The observer need not have a preimage. Thus `A ⊆ S.filter (fun m ↦ ‖z₀-nativeGridCenter o a m‖ ≤ 2*C*R)`. Apply `Finset.card_le_card` and the existing `nativeGrid_ball_card_le o z₀ a S` once. Its coefficient `2*(2*C*R)/a` gives `4*C*R/a`. This argument uses no division by `C`.
2. Choose each dyadic label with `exists_nat_pow_near` for the true weight, which is at least one. A selected point in shell `j` belongs to the closed image ball of radius `d*2^(j+1)`. Applying the first theorem and multiplying by `(a/d)^n` leaves the factor `4*C*2^(j+1)+a/d`. The bound `a/d ≤ 1 ≤ 2^j` gives `(8*C+1)*2^j`, before raising to source dimension `n`. This is uniform in the observer and in the finite truncation.
3. Feed those actual shells into `packetWeight_shell_sum_le_twice` with mass `(a/d)^n` and cap `(8*C+1)^n`. The exponent condition is `n<K`, with `n` equal to the source lattice dimension, regardless of the dimension of `F`.

The estimates cover `C=0`, `R=0`, `n=0` and `S=∅`. No use of `C⁻¹` or an ambient observer inverse is justified in those cases. A mere forward Lipschitz estimate permits compression of arbitrarily many selected source indices into one ball. The chosen inverse bound precisely prevents the offending compression. Ordinary equality of physical centers in two different input charts does not merge their labels; a union of finitely many chart families must sum their individual prices or otherwise account for multiplicity.

## Reused inputs and downstream ownership

- `Convergence/Smoothing/NativeGridOverlap.lean` defines the original centers, window cover and `nativeGrid_partition_overlap`. It controls partition supports at a physical point and gives finite subcovers. It contains no arbitrary-radius image-center ball estimate.
- `NewBatch08/NativeGridCounting.lean` supplies `nativeGrid_ball_card_le`, `nativeGrid_packet_shell_count` and `nativeGrid_packet_sum_le` for the one unchanged lattice. The ball theorem is sufficient after selecting an actual source anchor. No coordinatewise lattice count or integer interval estimate is repeated.
- `Reference/HeightCharts.lean:25` gives `exists_chart_antilipschitz_of_injective_fderiv` on an actual local domain. B07 `Sublevel/UniformInverseLipschitz.lean:18` supplies compact uniform inverse-Lipschitz control from its parameterized inverse hypotheses. The API accepts a lower Lipschitz estimate on the *same* `D` containing all selected centers. Smoothness, injectivity at one point, or local charts with unrelated constants do not supply this global-on-`D` hypothesis automatically.
- Mathlib `AntilipschitzWith.le_mul_dist` in `Topology/MetricSpace/Antilipschitz.lean` is the metric inequality used here. `Metric.IsCover.image_lipschitz` in `Topology/MetricSpace/Cover.lean` transforms coverings and their radii. Pinned `GlobalEmbedding.Offline.VolumePacking.packing_card_le_scale_free` assumes lower and upper measures as well as separation. Neither gives this count from the real image of the actual source lattice under the displayed hypotheses.
- The shell/count pair can feed W3's summation, `sampled_metric_diagonal_jet_le_of_bucket_counts`, or W7's bucket-indexed genuine intensity/diagonal consumer with bucket positions `m ↦ f (nativeGridCenter o a m)`. A scalar chart image alone supplies neither physical covector/velocity transport nor a change-of-variables Jacobian, nor a normalized Fourier quadrature error. The existing owners retain those producers. No update to the published G1–G4 or to a physical endpoint is proposed here.

The read-only main scan through `f955d3cdaa5814fb0934e9c317f795b9ea9327d6` fetched all 44 changed Lean/Markdown files since `c3d6c9fa51784459d99e52f9c9dc6fd025bea538`. Relevant changes were the team's single-grid results. The Issue #1 check covered 360 entries through `7444617356`. Root will recheck the public claim immediately before allowing code.
