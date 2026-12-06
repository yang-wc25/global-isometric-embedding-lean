import CriticalEmbedding.Foundations.Target

/-!
# Reference interfaces proposed for phase-one review

These definitions specify obligations; they contain no proof of their existence.
They are confined to the Reference.Draft namespace and are not imported by the
public entry point. The coordinator has not frozen the shared interfaces.
The approximate metric contract explicitly quantifies over smooth positive
metrics and keeps the same horizontal map in every conclusion.
-/

noncomputable section
open Set Manifold Bundle Topology
open scoped ContDiff ENNReal

namespace CriticalEmbedding.Reference.Draft
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

abbrev Form (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  (x : M) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E n) x)

abbrev Metric (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)

def heightExists (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∃ b : M → E (2*n+1),
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) ∞ b ∧ IsEmbedding b ∧
    ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n+1)) b x)

def horizontalStart (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∃ u : M → E (2*n-1), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
    ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)

def c1Realizes (g' : Metric n M) (f : M → E (2*n-1)) : Prop :=
  ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) 1 f ∧
  (∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) f x)) ∧
  GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) f =
    (fun x => (g'.inner x).toLinearMap₁₂)

def heightMargins {a : ℕ} (b : M → E a) (d : M → M → ℝ) (cb db : ℝ) : Prop :=
  0 < cb ∧ 0 < db ∧
    (∀ x y, y ∈ connectedComponent x → x ≠ y → 0 < d x y) ∧
    (∀ x y, y ∈ connectedComponent x → cb * d x y ≤ ‖b x - b y‖) ∧
    (∀ x y, y ∉ connectedComponent x → db ≤ ‖b x - b y‖)

def approximationContract (g' : Metric n M) (f : M → E (2*n-1)) : Prop :=
  ∀ L₀ : ℝ, 0 ≤ L₀ →
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧
      ∀ A : ℝ, 0 < A → A < A₀ → ∀ t : Metric n M,
        (∀ x, ∀ v : TangentSpace 𝓘(ℝ, E n) x,
          |g'.inner x v v - t.inner x v v| ≤ L₀ * A^2 * g'.inner x v v) →
        ∀ η : ℝ, 0 < η → ∃ u : M → E (2*n-1),
          ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ u ∧
          (∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) u x)) ∧
          (∀ x, ∀ v : TangentSpace 𝓘(ℝ, E n) x, v ≠ 0 →
            let e := t.inner x v v - GlobalEmbedding.Paper.inducedMetric
              (I := 𝓘(ℝ, E n)) u x v v
            0 < e ∧ e < η * g'.inner x v v) ∧
          (∀ x, ‖u x - f x‖ ≤ C * A) ∧
          (∀ x, ∀ v : TangentSpace 𝓘(ℝ, E n) x,
            GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n))
              (fun y => u y - f y) x v v ≤ (C*A)^2 * g'.inner x v v)

end CriticalEmbedding.Reference.Draft
