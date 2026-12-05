# Independent review of the immersion adapter

## Input and output

A formal monomorphism consists here of fiberwise real linear injections `A(x) : TₓM → F` whose evaluation `(x,v) ↦ A(x)v` is smooth on the actual tangent bundle. The existence claim for the immersion is conditional on this input. It must return one smooth `u : M → F` whose own derivative `du(x)` is injective for every `x`.

| Step | Mathematical and Lean boundary |
| --- | --- |
| HB1 | Evaluate the supplied total-space smooth map on the local inverse-trivialization vectors, then use the existing smooth Hom-bundle criterion. Each chosen inverse trivialization is local at its own base point. The resulting section has exactly `A(x)` as its value. Its finite-dimensional source model can have corners, and its real normed target need not be finite-dimensional. |
| HB2 | The full first-jet relation tests injectivity on all of `TₓM`. In local coordinates this is the open set of injective linear maps. At an injective jet, the forbidden slice is the image of a source hyperplane under that jet. If the target dimension is strictly larger, the forbidden subspace has codimension at least two, and its complement is ample. These facts need no global tangent frame. |
| HB3 | The zero-valued formal jet has derivative component `A(x)` transported to the target tangent space at zero. Being a formal jet does not require it to be the derivative of the zero map. The existing open-ample theorem deforms this jet and returns a holonomic solution with an injective derivative. The relative set may be empty. The actual provider assumes finite-dimensional boundaryless models, a smooth Hausdorff sigma-compact source, and a finite-dimensional normed target. A compact source is sigma-compact. |
| HB4 | At target dimension `2n−1`, strict dimension inequality is equivalent to `2 ≤ n` for natural `n`. Composing with the first B02 package still takes the two global unit orthogonal normal fields of the given immersion as inputs. The conclusion concerns the derivative of the new horizontal immersion. The original Reference L30–L35 finite corrugation is a separate route which uses `a−n≥2`, hence `n≥3` at this target. |

The pointwise ample proof fixes one jet `σ` before writing its source dual pair as `q : DualPair E` and its linear part as `L : E →L[ℝ] F`. Lean's underlying type of that one tangent fiber reduces to the model vector space. The `change` exposes the same slice at that same jet. No transition map is set equal to the identity, and this pointwise identification supplies no continuous or smooth frame on `TM`. Openness uses the actual one-jet bundle chart changes. HB1 separately checks differentiability with the genuine tangent-bundle total-space structure.

The critical seed adapter (HB5) uses `7 ≤ n` to fit the separating height in the existing target split. Given the independent positive metric and a supplied smooth tangent monomorphism, it returns a smooth closed embedding in `ℝ^sₙ` with `g−γ(F) ≥ ¼g` on tangent diagonals. Its height readout and the map use the same constants for the two separation margins. This is a strictly short initial map. It requires subsequent metric correction to obtain an isometric embedding.

The distance in both margins uses the tangent norm of the supplied metric `g`. In HB5 the combined imports exposed a second Lean instance path to an extended norm. The first elaboration failed because the two instance expressions were not definitionally equal. The revised statement installs the extended norm through the exact fiber norm construction in Mathlib's `Topology/VectorBundle/Riemannian.lean` at line 444, using `g.toRiemannianMetric.toCore x`, `continuousAt x` and `isVonNBounded x`. It then applies the original reference seed directly. There is no choice of model norm, rescaling of distance or change to the reference proof in that construction. The elaboration failure concerns the presentation of these instances and gives no counterexample to the manuscript or the reference seed.

## Tests against stronger readings

* On the unit circle, evaluation of the global angular one-form gives a smooth fiberwise monomorphism into the real line. Every smooth real-valued function on that compact circle has a critical point. Thus one cannot replace the strict inequality in the general adapter by equality.
* With target the plane, take `A(v)=(dθ(v),0)` on the same circle. Its first component integrates to `2π` around the circle, so no globally defined `u` has `du=A`. Nevertheless smooth plane immersions exist, including circles of radius two, whose induced metric is four times the unit-circle metric. The genuine-immersion conclusion alone imposes neither the original differential nor its Gram form.

The fixed export at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` contains the native jet constructor `GlobalEmbedding.Paper.smoothHom_zeroJet`, the frame-free linear lemma `framedPartial_kernelImage_codim`, and `openAmpleMap_exists_smooth_solution`. This last theorem returns an actual smooth map whose jet is in the relation. The external reference at `33ab3d626854a0f0f04ed5772e3102d652e96475` supplies the comparison formulation in `SphereEversion/Global/Immersion.lean`. The adapter must use the single vendored jet type throughout.

## Verification

All six adapter files passed Lean 4.35.0 with their full imports, `-j1` and `-DwarningAsError=true`. Each current source SHA-256 was recomputed and matched to its successful manifest row. The following Git blob identifiers were independently computed from those same source bytes.

| Source | Strict run in `Logs/` | Git blob |
| --- | --- | --- |
| `TangentHomSection.lean` | `1796488844888599705` | `25809bbbceff605ea4875bdc4be43e4d390ef70b` |
| `FullImmersionRelation.lean` | `1796489487762503852` | `846c6405e575e6429ad5b84d80899d5ee77b52fb` |
| `ImmersionAdapter.lean` | `1796489487762503852` | `0c441d726403a93f74c3376bd774727088063148` |
| `NormalImmersionAdapter.lean` | `1796490057889693623` | `35ce305e612138d8e09218f89b9e3733990ba485` |
| `CriticalSeedAdapter.lean` | `1796490922955879087` | `2ee35dfd252e7b4e493875295e3a54ce7016cf25` |
| `Checks/ImmersionAdapterAxioms.lean` | `1796490922955879087` | `4fec54b88a1f13c02e9be628c1ab270cebe8ee9b` |

The combined check imports both production endpoints. Its raw exit-zero log has SHA-256 `2f1051f8dfaa55b7678aeefbba7e5a863a90fac9f021d7313d65cd9b9c8cb04e`. Its twelve fully qualified declaration names match the twelve source commands in order. Every declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`. In particular the corrected HB5 typechecks by direct application of the original seed with the metric that the caller supplied.

Three earlier revisions exited one. HB2 first failed during elaboration of the ample slice, HB4 on a shadowed implicit argument name, and HB5 on the two fiber-norm instance paths described above. Each failed source has a different hash from the corresponding successful source. Only the corrected files and exit-zero queries enter the table. The frozen first cancellation package retains its own receipts.

### Prepublication Lake verification

The explicit adapter check target completed 3,092 Lake jobs in 346.641 seconds. The default Lake target then completed 2,608 jobs in 2.953 seconds. All six source files also passed individual `lake env lean -j1 -DwarningAsError=true` runs. The default target checks the proposition definition; the explicit target and source checks exercise the adapters.

For `Logs/adapter-prepublication/manifest.json` (SHA-256 `cb50d7896ce1815305f360a8ace5d75647ee2f690c1696191156cb89ece04652`), an independent check reproduced all six SHA-256 and Git blob pairs, all eight command lines and all eight raw log SHA-256 values. Every log ends in exit zero. The final log reports the twelve declaration identities in exact source order, each depending on the three standard axioms listed above. No adapter source changed during this run.
