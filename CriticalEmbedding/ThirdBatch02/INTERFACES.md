# Frozen local interfaces

These are two proposed theorem signatures, not proved declarations. Their local dependency graph is checked before source production. The shared project DAG remains unfrozen.

## C02-H2

```lean
import CriticalEmbedding.Reference.MetricReserve

noncomputable section
open Bundle Manifold
open scoped ContDiff
namespace CriticalEmbedding.ThirdBatch02
open CriticalEmbedding.Phase1

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem contracted_horizontal_metric_reserve
    (g' : Reference.Draft.Metric n M)
    (H : CovariantTwoTensorField n M) (hH : IsSmoothSymmetricTensor H)
    (Fhat : M → E (2*n-1))
    (hFhat : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ Fhat)
    {C L A : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hA : 0 < A)
    (hsmall : (1+C+L)*A^2 ≤ 1/2)
    (hdebit : ∀ x v, |H x v v| ≤ L*A^2*g'.inner x v v)
    (happrox : ∀ x v, |GlobalEmbedding.Paper.inducedMetric
        (I := 𝓘(ℝ, E n)) Fhat x v v - g'.inner x v v| ≤ C*A^2*g'.inner x v v) :
    let K := 1+C+L
    let P : M → E (2*n-1) := fun x => (1-K*A^2) • Fhat x
    let Γ := fun (Q : M → E (2*n-1)) =>
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) Q
    ∃ t : Reference.Draft.Metric n M, t.inner = g'.inner - H ∧
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ P ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) P x)) ∧
      (∀ x v w, Γ P x v w = (1-K*A^2)^2 * Γ Fhat x v w) ∧
      ∀ x v, A^2 * g'.inner x v v ≤ t.inner x v v - Γ P x v v ∧
        t.inner x v v - Γ P x v v ≤ (2*K+C+L)*A^2*g'.inner x v v ∧
        g'.inner x v v / 8 ≤ Γ P x v v
```

## C02-NT

```lean
namespace CriticalEmbedding.ThirdBatch02

open scoped Topology

theorem exists_local_normal_offset_chord_lower {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 2 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ U ∈ 𝓝 a,
      ∀ x ∈ U, ∀ y ∈ U, ∀ v w : F,
        v ∈ (LinearMap.range (fderiv ℝ f x).toLinearMap)ᗮ →
        w ∈ (LinearMap.range (fderiv ℝ f y).toLinearMap)ᗮ →
        ‖v‖ ≤ r → c * ‖x - y‖ ≤ ‖(f x + v) - (f y + w)‖

end CriticalEmbedding.ThirdBatch02
```
