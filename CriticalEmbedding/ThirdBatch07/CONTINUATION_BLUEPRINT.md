# C07.H7Cross: reviewed continuation of the same dependency refinement

Status: exact interfaces and dependency edges reviewed locally before implementation; not native acceptance. The remote API reported a shared rate-limit error at 2026-12-06 16:23:55 UTC. This continuation remains within the existing ThirdBatch07 claim; it does not claim new Installation or other-window paths. It will be published before its proof package when ordinary API access resumes.

Edges: the existing scalar A3 conclusion feeds T4 (the actual continuous bilinear form and full operator norm). The existing previous-width positive-jet producer and affine support pullback feed P1, which then invokes the same A3 conclusion for actual old physical columns. No new parameter class or theorem-level hypothesis is introduced into Theorem 1.

# Full native bilinear mixed-Gram estimate

Proposed extension of C07.H7Cross, after the ordered identity and finite scalar budget. This adds one theorem in `CriticalEmbedding.ThirdBatch07.MixedGramTensor`, with direct imports `CriticalEmbedding.ThirdBatch07.MixedGramJets`, `CriticalEmbedding.Installation.SlowRadius` and `CriticalEmbedding.Installation.NativeCircleTensor`. The types and namespace openings match the frozen scalar signature. `D` and `V` denote the real Euclidean spaces of dimensions `n` and `N`.

```lean
theorem packet_gram_cross_divided_tensor_jets (J : ℕ) (O S : Set D)
    (hO : IsOpen O) (hSO : S ⊆ O) (s : Finset ι) (z : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hU : ∀ i ∈ s, ContDiffOn ℝ (J + 1 : ℕ) (U i) O)
    (bU : ∀ i ∈ s, WeightedJetBound J nativeScale S (U i) (P i))
    (hdU : ∀ i ∈ s, positiveJets J S (U i) (t * P i))
    (hb : ∀ j ∈ z, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hW : ∀ j ∈ z, ContDiffOn ℝ (J + 1 : ℕ) (W j) O)
    (bW : ∀ j ∈ z, WeightedJetBound J nativeScale S (W j) (Q j))
    (hdW : ∀ j ∈ z, positiveJets J S (W j) (t * Q j))
    (horth : ∀ x ∈ O, ∀ i ∈ s, ∀ j ∈ z,
      x ∈ tsupport (a i) → x ∈ tsupport (b j) → inner ℝ (U i x) (W j x) = 0) :
    let main := μ • packetPosition s a U
    let donor := (μ / (2 * C)) • packetPosition z b W
    JetBudget J nativeScale O S
      (fun x => (μ ^ 2)⁻¹ •
        (nativeChartGramForm (fderiv ℝ (main + donor) x) -
         nativeChartGramForm (fderiv ℝ main x) -
         nativeChartGramForm (fderiv ℝ donor x)))
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ s, A i * P i) * (∑ j ∈ z, B j * Q j) *
        (2 * t + t ^ 2)) / C)
```

**Dependencies.** From the original factors, finite sums, products, and fixed scalar multipliers give the same two C^(J+1) packet maps. Their differentials are C^J on the open buffer. The existing public `Installation.nativeChartGramForm` in `SlowRadius.lean` (blob `494d779ee883bc285db9ae3d899c67bb51f74345`, lines 105–107) sends A to `(ContinuousLinearMap.toSesqForm A).comp A`. This supplies the continuous bilinear representation of the actual differential Gram, including the slot order at lines 130–135. Continuous linear composition gives C^J for each of the three Gram fields, their difference and its normalized scale. No smoothness of the combined tensor is a new hypothesis.

At each pair of unit slots the normalized form evaluates to the exact scalar field in `MixedGramJets.packet_gram_cross_divided_jets`. Invoke that theorem for arbitrary v,w in the closed unit ball, on the same O,S with the same K. The smoothness just obtained and `NativeCircleTensor.norm_jet_of_unit_slots` (blob `03ca5344b957f4e5020dc15469576db74f39078f`, lines 76–97) then yield the full iterated-derivative operator bound. For its numerical nonnegativity input one can use the scalar theorem at v=w=0. That use also works when n=0, either index set is empty, or S is empty. The grade J=0 does not need separate regularity. This is a local physical form and its finite native C^J estimate. Bundle identifications on chart overlaps and a uniform price from the actual elected global data are still geometric inputs.

# Actual physical columns at independent old widths

The candidate module is `CriticalEmbedding.ThirdBatch07.PhysicalMixedGram` and its only project import is `CriticalEmbedding.ThirdBatch07.MixedGramJets`. Use the existing notations and namespaces from the frozen J2 interface. The following candidate belongs to `CriticalEmbedding.ThirdBatch07.PhysicalMixedGram`.

```lean
theorem packet_gram_cross_divided_jets_of_physical_frames
    (J : ℕ) (O S Ω : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (c : D) (s : {r : ℝ // 0 < r})
    (hmap : Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω)
    (I : Finset ι) (L : Finset κ)
    (a : ι → D → ℝ) (U : ι → D → V) (b : κ → D → ℝ) (W : κ → D → V)
    (r : ι → {u : ℝ // 0 < u}) (r' : κ → {u : ℝ // 0 < u})
    (A P : ι → ℝ) (B Q : κ → ℝ)
    (μ C t : ℝ) (hμ : μ ≠ 0) (hC : 0 < C) (ht : 0 ≤ t)
    (v w : D) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : ∀ i ∈ I, JetBudget (J + 1) nativeScale O S (a i) (A i))
    (hb : ∀ j ∈ L, JetBudget (J + 1) nativeScale O S (b j) (B j))
    (hU : ∀ i ∈ I, JetBudget (J + 1) (r i) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (U i) (P i))
    (hW : ∀ j ∈ L, JetBudget (J + 1) (r' j) Ω
      ((fun y : D => c + (s : ℝ) • y) '' S) (W j) (Q j))
    (hsU : ∀ i ∈ I, (s : ℝ) ≤ (r i : ℝ))
    (hsW : ∀ j ∈ L, (s : ℝ) ≤ (r' j : ℝ))
    (htU : ∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ t)
    (htW : ∀ j ∈ L, (s : ℝ) / (r' j : ℝ) ≤ t)
    (horth : ∀ p ∈ (fun y : D => c + (s : ℝ) • y) '' O, ∀ i ∈ I, ∀ j ∈ L,
      p ∈ tsupport (fun q => a i ((s : ℝ)⁻¹ • (q - c))) →
      p ∈ tsupport (fun q => b j ((s : ℝ)⁻¹ • (q - c))) →
      inner ℝ (U i p) (W j p) = 0) :
    let main := μ • packetPosition I a (fun i y => U i (c + (s : ℝ) • y))
    let donor := (μ / (2 * C)) • packetPosition L b (fun j y => W j (c + (s : ℝ) • y))
    JetBudget J nativeScale O S
      (fun x => (coordinateGram (main + donor) x v w - coordinateGram main x v w -
        coordinateGram donor x v w) / μ ^ 2)
      ((((2 : ℝ) ^ J) ^ 3 * (∑ i ∈ I, A i * P i) * (∑ j ∈ L, B j * Q j) *
        (2 * t + t ^ 2)) / C)
```

Set `Φ y = c + s • y`. The physical amplitude attached to the native coefficient `a i` has the unique expression `fun q => a i (s⁻¹ • (q-c))`. Mathlib's `tsupport_comp_eq_preimage` for the affine homeomorphism identifies its pullback support with `tsupport (a i)`. The identical argument applies to the donor. This allows physical orthogonality checked only on the two intersecting actual supports inside `Φ '' O`. The `a,b` estimates stay in the native coordinate because the carrier derivatives there have finite cost.

On each physical frame, use `NativeCircleJets.previous_width_positiveJets` with its own paid width on the physical points `Φ '' S`. For the order-zero estimate use the physical frame value. Every positive order through `J` is bounded by `(s/rᵢ) Pᵢ ≤ Pᵢ`. The separate positive-jet budget through order `J+1` follows from `(s/rᵢ) Pᵢ ≤ tPᵢ`. Pull back regularity on `Ω` by smooth affine composition using `hmap`, then use `packet_gram_cross_divided_jets` on the same two packets. All the physical derivatives and topological supports are those of the original columns and coefficients. A geometric owner must still construct and bound these data. A full tensor norm may consume the fixed-slot conclusion in a separate module.

## Independent static review

The reviewer read T4's 3478-byte exact signature (Git blob 231d5fe8b8f287f5cd92729f7d3f7e9e866fa41b), checked nativeChartGramForm against SlowRadius.lean and the uniform unit-slot promotion against NativeCircleTensor.lean, and accepted the complete type and dependency order. The smoothness of the displayed form is derived from the original scalar/column regularity; it is not assumed. The zero-slot invocation obtains budget nonnegativity even for zero source dimension or empty finite sets.

The reviewer separately read P1's 3528-byte exact signature and checked the single affine homeomorphism, both physical inverse-pulled scalar supports, arbitrary physical set Omega with MapsTo, distinct positive paid old widths, and the two inequalities s/r_i ≤ 1 and s/r_i ≤ t. Raw J+1 weighted derivatives on the actual physical image supply both native budgets; no small native-column or Gram conclusion is assumed. This is a chart-level physical consumer and does not construct the global elected fields or their overlap identifications.

Both interfaces were reviewed before proof bodies. Their native checks and full axiom queries remain required. The root initial five public theorems are also still awaiting native verification at this freeze.
