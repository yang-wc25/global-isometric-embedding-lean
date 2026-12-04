# Endpoint inputs and witness

The draft Foundations module at `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` supplies `CriticalEmbedding.E`, `criticalDim`, `PrescribedMetricAt.{u}` and `PrescribedMetricTarget.{u}`. Window 10 leaves these declarations and the public entry point with their owners. The following signatures describe proposed boundaries for review while `dag.json.frozen = false`. [InterfaceChecks.lean](InterfaceChecks.lean) adapts the three geometric declarations in the [published phase-one Foundations module](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/88a480c880f0e77c33557b1231b2a0d4f98f9d0a/CriticalEmbedding/Foundations/Phase1/Interfaces.lean) to the endpoint. Their exact inputs are mapped in [REUSE_AUDIT.md](REUSE_AUDIT.md#foundations-ownership).

## E01 — one threshold for all inputs

The conclusion at line 3720 needs a fixed finite list of *kinds* of estimates. A test at dimension `n` can itself assert uniformity over positions, directions, or markings depending on `n`. Its proof must supply a single tail for all these internal parameters. Constructing a fresh finite list of thresholds after seeing `M`, `g`, the atlas, or a derivative grade gives a different quantifier order.

The existing [DimensionChecks.lean](DimensionChecks.lean) expresses a finite conjunction by `CriticalEmbedding.Endpoint.onTail_forall_mem`. Its concrete arithmetic results account for part of the input list. The remaining predicates, constants and individual uniform tails are upstream mathematical obligations listed in [BLUEPRINT.md](BLUEPRINT.md). For a filter-based caller the pinned Mathlib signature is

```lean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
open Filter

example {ι : Type} [Finite ι] (test : ι → ℕ → Prop)
    (h : ∀ i, ∀ᶠ n in atTop, test i n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i, test i n :=
  Filter.eventually_atTop.mp (Filter.eventually_all.mpr h)
```

Each actual `test i` needs its own proof. The tail and its witness should be proved at the level of `ℕ`, independently even of the choice of source universe used in E02. Numerics of R, G, C, S, P and I supply the dimension tests; Q and L need a proof that their later choices at fixed dimension introduce no new lower bound depending on geometry or grade. F05 supplies provenance and scope comparisons.

## E02 — the map that the convergence proof constructed

For a fixed eligible `n`, suppose the original limiting sequence supplies `F` and the following evidence. The source type and instances are written out so an unintended `Nonempty`, orientation or global frame cannot enter a public theorem.

```lean
import CriticalEmbedding.Endpoint.InterfaceChecks
open Bundle Manifold Topology CriticalEmbedding CriticalEmbedding.Endpoint
open scoped ContDiff
universe u

section
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
local notation "IM" => 𝓘(ℝ, E n)
local notation "IC" => 𝓘(ℝ, E (criticalDim n))

example (g : ContMDiffRiemannianMetric IM ∞ (E n) (TangentSpace IM : M → Type _))
    (F : M → E (criticalDim n)) (hs : ContMDiff IM IC ∞ F)
    (hi : Function.Injective F)
    (hg : GlobalEmbedding.Paper.inducedMetric (I := IM) F =
      fun x => (g.inner x).toLinearMap₁₂) :
    ∃ f : M → E (criticalDim n),
      ContMDiff IM IC ∞ f ∧ IsEmbedding f ∧
      (∀ x, Function.Injective (mfderiv IM IC f x)) ∧
      GlobalEmbedding.Paper.inducedMetric (I := IM) f =
        (fun x => (g.inner x).toLinearMap₁₂) :=
  ⟨F, sameMap_conclusion g F hs hi hg⟩
end
```

| Required proof | Producer and manuscript evidence |
|---|---|
| `hs` on one fixed map at every order | L02–L04. Lines 3664–3673 use absolute summability in each grade and uniqueness of the uniform limit. |
| `hg` for the given `g` | L04–L05 with Q04. Lines 3673–3686 identify the *original* metric residual at the actual map. Testing a linearized or frozen form gives insufficient input. |
| `hi` on all of `M` | R01, R03, I02, L04–L05. Within a component the retained height has a positive lower chord bound. Distinct components retain a positive gap, when such pairs exist (3688–3712). Both estimates apply to the same height projection of `F`. |
| Differential injective at each point | The Foundations producer for `injective_mfderiv_of_prescribedMetric` applies `g.pos` to a hypothetical nonzero difference of tangent vectors. The Gram value would vanish by `inducedMetric_apply`. Lines 3673–3676. |
| Topological embedding | The Foundations producer for `sameMap_conclusion` uses `hs.continuous.isClosedEmbedding hi` and the underlying `IsEmbedding`. Lines 3712–3715. |
| Empty source, including `n = 0` | The Foundations producer for `exists_witness_of_isEmpty` uses the constant zero map, whose differential and metric conditions are indexed by the empty source. Lines 51 and 3711. Only a branch of an existence proof may introduce `[IsEmpty M]` or `[Nonempty M]`. |

The phase-one Convergence packet published at `03a4ae9d9160d9e47416e9fc4813452f474171df` identifies a checked conditional producer for the first two rows, `GlobalEmbedding.Offline.smooth_repair_series_metric_limit`. Set `N := criticalDim n`, `F0` equal to the smooth installed map, `f j := (s * μ) • V j` equal to the actual physical update, and the supplied metric family equal to `fun x ↦ (g.inner x).toLinearMap₁₂`. Identifying every actual iterate with its finite partial sum ensures that `hs` and `hg` returned by this producer concern precisely `F x = F0 x + ∑' j, f j x`. Its proof also identifies the first differentials of these partial sums. [Convergence interface and substitutions](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/03a4ae9d9160d9e47416e9fc4813452f474171df/CriticalEmbedding/Convergence/INTERFACE_CANDIDATES.md)

Two analytic inputs remain. (1) Construct the common summable control `t : ℕ → ℝ` on the actual update indices. For each point choose one open physical chart neighborhood that works for **every** order, prove all increments are smooth there, and for each order bound their iterated chart derivatives uniformly on that neighborhood by `C * t j` after some index. (2) Set `delta j := μ * Real.sqrt (h j)`, prove it tends to zero, and identify the difference between the original metric and the Gram form of each actual partial sum with `delta j ^ 2 • Hseq j`. Each evaluation `Hseq j x v w` must be eventually bounded for fixed tangent vectors. The block estimates, physical coordinate transfers and Q04's full residual must establish these inputs on the same sequence. The series theorem then supplies smoothness and exact metric equality. The surviving within-component chord slope and cross-component height gap must still prove `hi` for that sum before applying the Foundations embedding adapter. [Convergence proof obligations](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/03a4ae9d9160d9e47416e9fc4813452f474171df/CriticalEmbedding/Convergence/PROOF_ANALYSIS.md)

For nonempty disconnected sources the `hi` argument still ranges over every pair of points. Giving one map per component also requires a global construction in the original target and control of the resulting images. No such auxiliary construction is needed if L05 exports the stated global `hi`.

## E03 — assembly and checking

A dimension-only predicate and its already proved tail can be composed with an already proved fixed-dimension geometric result. The following *consumer signature* exposes the exact boundary. Both `hDim` and `hFixed` must eventually be supplied by actual theorems.

```lean
import CriticalEmbedding.Foundations.Target
open CriticalEmbedding
universe u

example (Dim : ℕ → Prop)
    (hDim : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Dim n)
    (hFixed : ∀ n : ℕ, Dim n → PrescribedMetricAt.{u} n) :
    PrescribedMetricTarget.{u} := by
  obtain ⟨N, hN⟩ := hDim
  exact ⟨N, fun n hn => hFixed n (hN n hn)⟩
```

The intended unconditional theorem has zero mathematical hypotheses and result `CriticalEmbedding.PrescribedMetricTarget.{u}`. E03 must check that exact type against the new proved declaration, then compile the public entry point and audit that declaration's transitive axioms. The examples here consume hypotheses; the proved lemmas in `InterfaceChecks.lean` discharge specific elementary deductions. Neither provides the geometric construction of the input map. See the endpoint validation record for exact executed commands and results.

The [initial independent compilation and axiom receipt](validation/interface-compile-initial.log) checked the pinned Foundations target and the earlier independent implementation of `InterfaceChecks.lean` (Git blob `d128af3549c8e78a7984cb8ccabd597f65142b8f`) with Lean 4.35.0. Both commands returned 0. Each of the three geometric helpers has axiom closure `[propext, Classical.choice, Quot.sound]`. The nonempty-manifold construction and a covering uniform dimension certificate are still open.

The current adapter calls `CriticalEmbedding.Phase1.embedding_and_injective_mfderiv_of_prescribed_metric g F hs hi hg`. With its result named `h`, the fixed-manifold result is `⟨F, hs, h.1, h.2, hg⟩`. In the empty branch it calls `CriticalEmbedding.Phase1.empty_witness g`. Window 1 published these declarations in commit `88a480c880f0e77c33557b1231b2a0d4f98f9d0a` (source blob `521440384e63d2e3a293a0243aa90bd47596174c`). The common DAG and integration interfaces remain in phase-one review.

All three Lean code blocks above were separately extracted and elaborated against the initial interface version and its pinned dependency search path with `LEAN_NUM_THREADS=1` and Lean 4.35.0. The commands were `lean -j1 Example1.lean` (finite-filter threshold), `lean -j1 Example2.lean` (same-map witness) and `lean -j1 Example3.lean` (uniform-threshold consumer). All three returned exit code 0. For the second example, `InterfaceChecks.lean` was first compiled to a scratch object and the three resulting axiom closures were printed again. These checks establish the signatures and elementary consumers. The proof obligations listed in E01 and E02 remain explicit.

The [source compilation log for the Foundations adapters](validation/final-source-compile.log) identifies each input by its Git blob, reports the exit status and prints the three geometric axiom closures at the synchronized revision. The [three executable signature checks](validation/documented-signatures.log) use the historical independent implementation.
