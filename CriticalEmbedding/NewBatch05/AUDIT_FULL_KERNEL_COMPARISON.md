# Independent audit of the full held kernels

Write `d₀` for the fixed pulse and `θ₀` for the fixed angle. The material point is `m`. The original held row acts on `Vₘ` at `((m,d),θ)`. Its fixed material row is `Lₘ = H((m,d₀),θ₀)`. Set `A = M × Θ` and `B = A × [0,1]`. Let `p : A → M` and `s : B → A` be the projections.

| Stage | Source and target | Inputs still required |
| --- | --- | --- |
| UT16 | Kernel of the full moving row on the cylinder to the pullback of the full reference kernel on `A`. Both full kernels carry their Euclidean-model kernel atlases. | Two smooth surjective rows acting on the same material bundle and its cylinder pullback, an independent smooth metric, and `dim A < rank V − q`. The model fiber is finite dimensional and Hilbert. |
| UT17 | Smoothness of the original row at both fixed marks on `M`, of the same fixed row pulled to `A`, and of the moving row in reordered cylinder coordinates. | The original row on `(M × D) × Θ` is smooth. Its pointwise surjectivity, when given, persists under all three substitutions. |
| UT18 | A continuous family of fiber equivalences is smoothed on the original Hom bundles. The selected forward and inverse sections act by one diffeomorphism of the original total spaces. | A compact Hausdorff smooth base, finite-dimensional models, continuous forward total-space action and an independent continuous Riemannian metric on the target. |
| UT19 | Both original Hom sections are smooth for one selected fiber equivalence and its inverse. Their evaluations furnish a diffeomorphism of the original full kernel total spaces. | The same two smooth surjections, given ambient metric, compact base, and strict rank bound as UT16. The target metric for smoothing is the pullback of the restriction to the reference kernel. |
| UT20 | The Euclidean-model kernel of a material row over a new base is diffeomorphic to the pullback of its original Euclidean-model kernel. A second diffeomorphism identifies iterated and composite pullbacks. | Smooth material row `L`, surjectivity, and smooth base maps. The iterated-pullback comparison itself requires a fiber bundle and smooth base maps. |

## The two marks and the material point

For `a = (m,θ)`, the reference row on `A` is `H((m,d₀),θ₀)`. For `b = ((m,θ),d)` the moving row is `H((m,d),θ)`. UT17's displayed evaluations express this difference directly. In particular, evaluating the moving row at a fixed pulse still leaves its angle free. The generic reference `R` in UT16 may be any smooth surjective row on `A`. Instantiating `Rₐ = L(p(a))` and returning to the pullback of the material kernel over `M` are separate steps.

The two-step material atlas comparison uses two base maps. On the final base `B` one can first take the Euclidean-model kernel of `L(p(s(b)))` on the ambient bundle pulled along `p ∘ s`. UT20 identifies this kernel with `(p ∘ s)*(ker L)`. Its pullback-composition diffeomorphism in the reverse direction then gives `s*(p*(ker L))`. At each stage a point has the same final base point `b` and the same material vector in `V(p(s(b)))`. A proof of smoothness in the respective atlases supplies the diffeomorphism. Equality of fiber types alone gives no such conclusion.

## Metric and rank

UT16 constructs the two stable splittings separately from the actual named rows and the restrictions of the supplied metric. The empty-prefix comparisons on the moving and reference sides identify both ambient vectors in the same `E(s(b))`. The finite chain receives that initial comparison and both split sequences from these constructions. At the terminal index the two full-prefix comparisons return its output to the actual full row kernels. The canonical zero/full changes preserve physical vectors. The intervening cancellation gives an equivalence that can act nontrivially on the physical vector.

The original fiber norms and topologies are explicit in the public interfaces. The target-prefix bundle atlases are fixed before the proof locally installs the matched norm and fiber inner product furnished by the restricted Riemannian metric. In particular, a varying prescribed metric does not supply an isometry to the fixed model norm. UT18 accepts a continuous target metric and expresses directional positivity using its own bilinear form `gₓ(Aₓv,Sₓv)`.

The strict bound `dim A < rank V − q` suffices for every successor. For `q = 0`, the unconditional zero-transition branch of UT14 remains available. The UT16 interface retains its uniform rank hypothesis in this case. The paper's stronger bound on the final kernel rank implies the displayed UT16 bound. The generic cylinder uses the closed interval with its smooth half-space model.

## Independent consumers

The metric consumer takes an arbitrary continuous target metric. It keeps the selected forward and inverse Hom sections smooth, and asks for every linear interpolation between the input fiber equivalence and the smooth one to be bijective. Strict positivity of the two endpoint pairings with the input excludes a kernel vector throughout the segment. Equality of the source and target fiber dimensions then gives surjectivity.

The mark consumer uses the real scalar row `(x,y) ↦ x + (d + θ)y` on the true closed pulse interval with a real mark parameter. At `d₀ = 1` and `θ₀ = 2`, the vector `(−3,1)` lies in the fixed kernel. Holding the angle and switching the pulse to zero gives a nonzero reading, as does holding the pulse and switching the angle to zero. All marked rows stay surjective because any scalar `r` is the image of `(r,0)`. This example tests the two substitutions made by the mark interface.

The material comparison consumer composes the two UT20 diffeomorphisms described above. It requests the actual Euclidean-model kernel atlas on the final base and the actual two-step pullback topology, with the source kernel vector and target material vector agreeing in both directions.

## Verification

All five producers passed strict compilation, and their successful receipts and object files were checked. `material_fixed_mark_rows_surjective` has an empty axiom closure. Each of the other 15 public declarations printed `propext`, `Classical.choice` and `Quot.sound`.

| Module | Public declarations | Strict source SHA256 | Imported object SHA256 |
| --- | ---: | --- | --- |
| `HeldKernelComparison` | 1 | `2c6a6032e862ddaf21a9dcc6453f69f3453e3408788079fe413c348e174eb0f2` | `fc4c6242411aba902599c63928619c2dd22d8bf4607db298788a0f7f04c85ef2` |
| `MaterialRowPullback` | 4 | `75f8fb2789e9e0d40a15faa2a55feddc39dde78d3003a45b3ffbea093659be9d` | `2ce5b2fcac85768483cefab11d3d1f8de1c354a677183f136b684382db6d502c` |
| `MetricBundleSmoothing` | 2 | `6e01871aacfdd400503322091a989ae96bd77a0fe126879267a66b0b93f57855` | `9ea25c51e7eafbf72e124a4db9da4f31a07bcb93215c55965276d2bb4dba8e4b` |
| `SmoothHeldKernelComparison` | 1 | `299cbd6c0637118154269858627ea7248ddb2ec8e28d98e6d8a2928f8c04609b` | `67e6e4988cb3561f24ea1c5db460a43b10fa1a2ffe835f651d45f2da656dc14f` |
| `MaterialKernelPullback` | 8 | `190d552ea2b844dc9f08432a67d4b8acd6f47111ac03b3d6b5929cef5c12935a` | `10d8bce8068a9b50cd100f17809dd4fbb21974dcbddb4735e2183bd05860b6ae` |

The independent reader passed strict attempt 03. It imported all five modules and queried every one of their 16 public declarations plus the three consumers above. The five producer sources, five imported objects and consumer source retained the same hashes throughout the run. Of the 19 native queries, 18 printed exactly `propext`, `Classical.choice` and `Quot.sound`. The pointwise surjectivity theorem printed an empty closure.

The reader source SHA256 is `c2c929ef1f823561006d2b6e7af8fa73e5753af3916c12eab390a5b6593ac8b6`, the reader object SHA256 is `c2b2d0602a5894952276d3fa4f37abe078a0c20fae80bc12cf3667a5fc4f8991`, and stdout SHA256 is `4c1709d375596e1450a7df666c34627cecc9a862a95048b677fc160677f9424e`. `verification/checks-full-kernel-comparison-independent-03.json` records the individual closures. Attempt 01 exposed an unsupported projection in a local notation and unused helper assumptions. Attempt 02 required an explicit source total-space topology when composing the two material diffeomorphisms. The successful proof supplies the existing Euclidean atlases in the concrete types of both intermediate maps. The exact consumer sources and original outputs are retained for all three attempts.

The prescribed-metric main embedding theorem and the geometric production of its initial held epimorphism remain open. These kernel comparisons apply to supplied smooth surjective rows.
