# A strictly short critical seed from a supplied stable bundle trivialization

**Status `superseded_by_B02_HB7`.** B02 published the HB3 immersion adapter and HB5 seed adapter in commit `a249026dce380858371e56fe2700fc467569c6f2`. B02 also registered the stable-input consumers as HB7b/c. That commit contains HB1–HB5. The HB7 implementation remains pending at that snapshot. B10 has no implementation of the duplicate wrapper. A caller holding the full evaluation witness `he` obtains the restricted witness required by HB7b/c as `contMDiff_stableTangentRestriction_of_full F U e he`. [HB1–HB5 publication](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442193406) · [HB7 registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442018865)

The retained signature analysis describes the inputs and conclusion of that handoff. The stable trivialization and its smoothness witness can serve every smooth positive metric on the same manifold.

## Input

Write `I = 𝓘(ℝ, E n)`. Take `hn : 7 ≤ n`, a Hausdorff compact smooth manifold modeled on `E n`, and `g : Reference.Draft.Metric n M`. The full stable-bundle input to `ObliqueTangentCancellation.lean` has three parts.

- A real normed model space `F`, a family `U : M → Type*` of real modules with fiber topologies, and the `TopologicalSpace (TotalSpace F U)`, `FiberBundle F U` and `VectorBundle ℝ F U` instances.
- A family `e : (x : M) → ((TangentSpace I x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E (2*n+1)`.
- Smoothness `he` of the single function `fun z ↦ e z.proj z.2` from the total space of `((TangentSpace I : M → Type _) ×ᵇ U) ×ᵇ Bundle.Trivial M (ℝ × ℝ)` to `E (2*n+1)`, using source model `I.prod 𝓘(ℝ, (E n × F) × (ℝ × ℝ))`.

| Hypothesis | How it is supplied |
| --- | --- |
| `T2Space M`, `CompactSpace M`, Euclidean charts and `IsManifold I ∞ M` | All are explicit in `CriticalEmbedding.PrescribedMetricAt`. |
| Boundary and countability for the immersion provider | The model with corners with identity charts is boundaryless. HB3 uses `SigmaCompactSpace M`, supplied by `CompactSpace.sigmaCompact`. HB5 exposes neither a boundary nor a countability hypothesis. If another consumer requires second countability, Mathlib's `ChartedSpace.secondCountable_of_sigmaCompact` uses the Euclidean chart model. |
| `7 ≤ n` | The critical seed uses this lower bound for its coordinate inventory. It implies the B10 bound `2 ≤ n` and the immersion dimension inequality `n < 2*n-1`. An eventual endpoint can take the maximum of 7 and its other dimension bounds. Its uniform threshold still requires the remaining constructions. |
| `g` | `Reference.Draft.Metric n M` abbreviates the exact `ContMDiffRiemannianMetric` type quantified in `PrescribedMetricAt`. The splitting carries no metric-compatibility hypothesis. |

## Signature analysis of the B02 handoff

The following archived sketch shows how B10's full-bundle result fits HB5 directly. It illustrates the type of the intermediate `G`. B02's registered HB7c handles the seed call after receiving the restricted witness. The sketch has no B10 production module or build.

```lean
  obtain ⟨G, hG, hinj⟩ :=
    exists_critical_tangent_injection_of_full_stable_bundle
      ((show 2 ≤ 7 by decide).trans hn) F U e he
  exact NewBatch02.exists_strictly_short_critical_embedding_of_tangent_monomorphism
    hn g G hG hinj
```

Here `G x : TangentSpace I x →L[ℝ] E (2*n-1)`, `hG` is smoothness of its evaluation on the total tangent bundle, and `hinj` proves fiberwise injectivity. HB3 applies the established maps h-principle and produces a horizontal immersion with injective derivative. Its theorem states no identity between that derivative and `G`. HB5 uses the existing reference seed on this immersion.

Preserve both local instances and the entire HB5 result. In the following expression `I` denotes the model specified above and the height readout depends on the same proof `hn`.

```lean
letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
letI : ∀ x : M, ENorm (TangentSpace I x) := fun x ↦
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.toRiemannianMetric.isVonNBounded x)
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
∃ f : M → E (criticalDim n),
  ContMDiff I 𝓘(ℝ, E (criticalDim n)) ∞ f ∧ IsClosedEmbedding f ∧
  (∀ x, Function.Injective (mfderiv I 𝓘(ℝ, E (criticalDim n)) f x)) ∧
  (∀ x v, (1 / 4 : ℝ) * g.inner x v v ≤ g.inner x v v -
    GlobalEmbedding.Paper.inducedMetric (I := I) f x v v) ∧
  ∃ cb db : ℝ,
    Reference.Draft.heightMargins (Reference.criticalHeightReadout n hn ∘ f)
      (fun x y ↦ (riemannianEDist I x y).toReal) cb db ∧
    Reference.Draft.heightMargins f
      (fun x y ↦ (riemannianEDist I x y).toReal) cb db
```

The two margins share the same positive `cb` and `db`. For points in one component, each readout separates points by at least `cb` times the prescribed Riemannian distance, which is positive for distinct points in that component. For points in different components, both readouts have separation at least `db`. The second local instance in the statement selects the very same tangent norm used by the reference distance.

## Proof status and remaining geometry

At the published commit, exact GitHub reads matched the complete previously audited local text and Git blobs of the following files.

| Published module | Git blob | Direct use |
| --- | --- | --- |
| `NewBatch02.ImmersionAdapter` | `0c441d726403a93f74c3376bd774727088063148` | HB3 imports B02's tangent Hom section and full immersion relation, and the existing framed partial immersion formal provider. The theorem requires positive codimension, a boundaryless model, Hausdorff and sigma-compact source, and a specified smooth fiberwise injection. |
| `NewBatch02.CriticalSeedAdapter` | `2ee35dfd252e7b4e493875295e3a54ce7016cf25` | HB5 imports HB3 and the reference critical seed. It applies both to the supplied tangent data and the arbitrary prescribed `g`. |
| `Reference.CriticalSeed` | `084f8617de1b8f2c59991488bc188a5de1175c8a` | The original height readout, distance and common margins give exactly the seed conclusion displayed above. |

Full-text readback confirmed both signatures have no source-nonemptiness or global-frame hypothesis. HB5 installs the fiber norm of the supplied `g` in its distance expression. Commit comparison reported a single commit ahead of parent `a85f6b858597df6cf839c88da374d5c0c858838d`. B02's `Logs/1796490922955879087-manifest.json` records strict exit 0 for HB5 and its combined axiom check. The seed theorem's log reports exactly `propext`, `Classical.choice` and `Quot.sound`. The fixed-commit request for `NewBatch02/StableImmersionAdapter.lean` returned 404. [Published commit](https://github.com/yang-wc25/global-isometric-embedding-lean/commit/a249026dce380858371e56fe2700fc467569c6f2) · [HB5 build report](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7442001853)

For arbitrary closed manifolds one must still supply `U, e, he`. In the paper, two global smooth orthonormal normal sections to the initial immersion determine the rank-`n−1` orthogonal complement and the displayed stable isomorphism at lines 150–166. A Lean producer must package the complementary family with its bundle topology and local trivializations and prove smoothness of the total-space evaluation on its full domain. The conditional B10 result consumes precisely those witnesses. The final prescribed-metric theorem additionally requires a correction construction which realizes the exact induced metric while retaining the embedding.
