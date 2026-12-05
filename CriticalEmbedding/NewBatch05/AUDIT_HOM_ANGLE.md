# Independent audit of material epimorphism transport and the angular quotient

The reader tests two consequences of UT25–27. Its predeclared contracts are in `HOM_ANGLE_PACKET_PLAN.md`, SHA-256 `985019947eaac7ecd7b557aeae42958639a9ee573c2569b0100397bc911a5593`. The first six packets account for 161 earlier native queries. This reader has eight production names and two independent consumer names.

## Production inputs

| Node | Source SHA-256 | Imported object SHA-256 | Strict receipt |
|---|---|---|---|
| HomEvaluation | `7ccccc7c9c1d126947a71a937d305e6e2a67317789ab83a7e5e334bee39768bf` | `fe6a1a490a18d7ddc4b120503f16062c25112c6860d3535a93205ed372812578` | `hom-evaluation-01.json` |
| OriginalMaterialKernelHom | `98dcdabcdfd19e82e68bc1bf053abcf3cd194750564eed396e0f0eda7badff12` | `fad46d279f54255586817a794ac9a914033ed48d370feb27b0b682bd50c1c0ea` | `OriginalMaterialKernelHom-receipt-01.json` |
| AngleAtlas | `1f5bdc58bf9dd4af3a82f6269358ca52899e678919fda08f28d561135a22db49` | `476a6b7de3435bec6f526534792e4fdfb7b22b8c8a8d891f650241e8c1eba47d` | `angle-atlas-03.json` |

All three producer strict processes exited zero. UT25 recognizes the actual Hom section of a family from its smooth total-space action when the source model is finite-dimensional. It also reads the two Hom sections of an already specified family of fiber equivalences from the two literal actions of a total-space diffeomorphism. UT26 supplies precisely one such comparison on the original material parameter base, after one fixed pulse and angle are chosen. UT27's one-dimensional atlas is on the existing quotient topology of `Real.Angle`. Its charts come from the analytic complex unit circle and its forward and backward maps are the existing `Real.Angle.toCircle` and principal argument taken modulo $2\pi$. The real-valued principal argument across its branch cut plays no role as a smooth global function.

## Material Hom section and surjectivity

The material bundle $E\to M$ is an arbitrary family of real topological modules, with the original additive groups, topology, continuous addition and scalar multiplication, and the given total-space and vector-bundle atlases. The normed model $G$ may be infinite-dimensional. Each pullback fiber uses the original structures at its material point. The theorem asks for no fiber norm or global identification of target fibers. The target on the original parameter space $Z=(M\times I)\times\Theta$ uses its actual pullback atlas along $p:Z\to M$. The native moving kernel, fixed kernel and pullback of the fixed kernel use exactly the topologies and bundle structures of the comparison theorem. The independent positive metric, both original fixed marks and the strict dimension inequality remain explicit.

A single selection supplies $S,\Psi$ together with the forward and inverse Hom smoothness and both total-space action formulas. For any *given* smooth fiberwise onto $R:K\to E$, the transported family is explicitly defined by $T_z=R_{p(z)}\circ S_z$. The total-space evaluation of $R$ is smooth by UT25. The fixed-kernel pullback lift is smooth by the pullback criterion applied to the identity. Consequently, after forgetting to the material target total space, the action of $T$ equals the composition of the chosen $\Psi$, that lift, and the actual evaluation of $R$. The base component is smooth by bundle projection. The pullback criterion yields smoothness in the target pullback, and UT25 in the reverse direction gives the stated Hom smoothness of exactly $T$. Surjectivity follows fiberwise from the given $R$ and the same $S$. The construction remains valid for a zero target and vacuously over an empty material base.

## Physical radian coordinates on the torus

For a finite type $P$, use the established `TerminalHaar.AngularTorus P`, the function type $P\to\mathrm{Real.Angle}$ with its ordinary topology. Its finite product chart uses the selected UT27 chart in each factor. The existing `free_finite_product_isManifold` supplies the actual native manifold. The smoothness assertion uses the ordinary model $P\to\mathrm{EuclideanSpace}_{\mathbb R}(\mathrm{Fin}\,1)$, identified with the Pi model by the existing proved equality. Each input coordinate is an ordinary real number. The map sends it to that number's own period-$2\pi$ quotient class.

At order $n$, compose smooth evaluation of the real coordinate, the circle exponential, and the inverse of UT27's diffeomorphism at that same order. The resulting angle equals the original real class by the forward evaluation formula and the identity for real representatives. The library's criterion for maps into a product of manifolds combines the coordinates. The parameter $n$ covers analytic and smooth orders; the empty index set requires no coordinate choices. The output equation evaluates each resulting coordinate by `toCircle` as exactly `Circle.exp` of the corresponding real number.

## Geometric scope

The material result is conditional on the specified smooth onto reference map. Its construction for the manuscript's fixed material kernel and target is still a separate geometric requirement. The angle result establishes the regularity and evaluation of the actual quotient parametrization. Integer-character derivatives, the held row's surjectivity, uniform lower bounds and approximation estimates have their own owners and proofs. The global prescribed-metric embedding theorem remains open.

## Native Lean check

The reader imports both original support modules directly. `CriticalEmbedding.Installation.TerminalHaar` supplies the actual torus type. `GlobalEmbedding.Paper.FreeFiniteProductManifold` supplies the existing product atlas and manifold results.

| Original support module | Source SHA-256 | Object SHA-256 |
|---|---|---|
| TerminalHaar | `6261035f43e02afe92bb2d5262c541e1a8a9a69b63497ef995b5e8e3eb0d7674` | `d57de94950390d581e54eecb8a45a67d6073c2008e4948f912dcad4e21169284` |
| FreeFiniteProductManifold | `10bbcf0a1496572fe680c8d7e25379d9709e12841a57ebfdf96860e4ca9d4ed0` | `c2db68df0d7a5270da9a5b7d08a040aa371df3e368c6586f7f1350c971e2dcf2` |

Lean 4.35 ran with one thread and warnings treated as errors under the common lock. Each attempt hashed the reader, the three producer sources and objects, and the two original support sources and objects before and after execution. All eleven identities agreed. The initial attempt exited 1 on three proof-local `letI` style diagnostics. Its native output already printed all ten queried declarations. The corrected complete reader exited 0 in 33.342837 seconds. Its only changes across attempts were the three proof-local bindings in the angular consumer.

All ten names below returned exactly `propext`, `Classical.choice` and `Quot.sound` in the successful native run. Names are relative to `CriticalEmbedding.NewBatch05`.

| Source | Native declarations |
|---|---|
| HomEvaluation | `contMDiff_bundleHom_iff_totalSpace`, `contMDiff_bundleEquiv_of_totalSpace_diffeomorph` |
| OriginalMaterialKernelHom | `exists_original_material_kernel_hom_comparison` |
| AngleAtlas | `realAngleChartedSpace`, `realAngle_isManifold`, `realAngleCircleDiffeomorph`, `realAngleCircleDiffeomorph_apply`, `realAngleCircleDiffeomorph_symm_apply` |
| Independent reader | `ChecksHomAngle.original_material_epimorphism_transport`, `ChecksHomAngle.angular_torus_quotient_contMDiff` |

| Frozen input or result | SHA-256 |
|---|---|
| Reader source | `b47420a4c725cf089ae62fc441056bb66d5a1f629b916fa51a0315f3a775d2fa` |
| Strict output | `8970775d74ae34176e86ac582f668eff4e7eba11d2ddf6ad43c3fb36c481d1b2` |
| Receipt | `f4a1d3d3ecd31badb050fd766049c90cadc5507d006a7fd49b0407b9a7431f9c` |
| Independent reader object | `6e8a9327fc9ce03231032cd166eef65a4be81a155427f6d4638cefdce30d9268` |

The full strict output and receipts are preserved in `verification/checks-hom-angle-independent-01.{log,json}` and `verification/checks-hom-angle-independent-02.{log,json}`. The exact source supplied to each run is preserved under `verification/attempt-sources/ChecksHomAngle-NN.lean`.
