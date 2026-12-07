import CriticalEmbedding.Stress.ReferenceNormalSprayIncidence
import CriticalEmbedding.Coefficients.Continuation.CommonElection

open Manifold GlobalEmbedding.Paper MeasureTheory Set
open scoped ContDiff InnerProductSpace BigOperators

namespace CriticalEmbedding.Stress

variable {E H M Y Z ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype ι] [Countable κ] {N : ℕ}
  {X : κ → Type*} {T : κ → Type*} {W : κ → Type*} {F : κ → Type*}
  [∀ k, NormedAddCommGroup (X k)] [∀ k, NormedSpace ℝ (X k)] [∀ k, FiniteDimensional ℝ (X k)]
  [∀ k, NormedAddCommGroup (T k)] [∀ k, NormedSpace ℝ (T k)] [∀ k, FiniteDimensional ℝ (T k)]
  [∀ k, NormedAddCommGroup (W k)] [∀ k, InnerProductSpace ℝ (W k)] [∀ k, FiniteDimensional ℝ (W k)]
  [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℝ (F k)]

local notation "D₄" => EuclideanSpace ℝ (Fin 4)
local notation "Amb" => EuclideanSpace ℝ (Fin N)
local notation "Raw" => (ι → D₄ →L[ℝ] Amb)

/-- One tuple of raw coefficients in any nonempty open region avoids every prescribed
kernel-graph equality on its marked chart and witness domain. All charts evaluate
the same spray and both readings at that tuple. -/
theorem referenceNormalSprayGlobalFamily_exists_avoiding_countable_kernelGraph_incidence
    (f : M → Amb) (π : Y → M) (R χ : ι → Y → ℝ) (A : ι → Y → D₄ →L[ℝ] Amb)
    (slow : Z → Y) (angle : Z → ι → Real.Angle) (r₀ r₁ : ι → Real.Angle → D₄)
    (mark : ∀ k, X k → Z) (τ : ∀ k, X k → ι → W k →L[ℝ] ℝ)
    (ν : ∀ k, X k → Amb →L[ℝ] F k) (p₀ : ∀ k, Raw × X k)
    (P : Set Raw) (hP : IsOpen P) (hne : P.Nonempty) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) f π R χ A
    let C := fun k (p : Raw × X k) ↦ ∑ i : ι, (τ k p.2 i).smulRight
      (ν k p.2 (Ω p.1 (slow (mark k p.2)) i (r₀ i (angle (mark k p.2) i))))
    let B := fun k ↦ C k (p₀ k)
    ∀ hB : ∀ k, Function.Surjective (B k),
      let J := fun k ↦ (B k).ker →L[ℝ] (B k).kerᗮ
      let Ψ := fun k (p : Raw × X k) ↦
        (supportedRankKernelGraph (B k) (hB k) (C k p),
         fun i ↦ ν k p.2 (Ω p.1 (slow (mark k p.2)) i (r₁ i (angle (mark k p.2) i))))
      ∀ D : ∀ k, Set (Raw × X k), (∀ k, IsOpen (D k)) →
        (∀ k, ContDiffOn ℝ ∞ (Ψ k) (D k)) →
        (∀ k p, p ∈ D k → Function.Surjective (fderiv ℝ (fun b ↦ Ψ k (b, p.2)) p.1)) →
        ∀ Oγ : ∀ k, Set ((ι → F k) × (X k × T k)), (∀ k, IsOpen (Oγ k)) →
        ∀ γ : ∀ k, (ι → F k) × (X k × T k) → J k, (∀ k, ContDiffOn ℝ ∞ (γ k) (Oγ k)) →
        (∀ k, Module.finrank ℝ (X k) + Module.finrank ℝ (T k) < Module.finrank ℝ (J k)) →
        ∃ q ∈ P, ∀ k (x : X k) (t : T k), (q, x) ∈ D k →
          ((Ψ k (q, x)).2, x, t) ∈ Oγ k →
          (Ψ k (q, x)).1 ≠ γ k ((Ψ k (q, x)).2, x, t) := by
  classical
  intro Ω C B hB J Ψ D hD hs hv Oγ hO γ hγ hdim
  let e : Raw ≃L[ℝ] (Fin (Module.finrank ℝ Raw) → ℝ) :=
    (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv
  let bad := fun k ↦ (fun w : Raw × (X k × T k) ↦ e w.1) '' {w |
    (w.1, w.2.1) ∈ D k ∧ ((Ψ k (w.1, w.2.1)).2, w.2) ∈ Oγ k ∧
    (Ψ k (w.1, w.2.1)).1 = γ k ((Ψ k (w.1, w.2.1)).2, w.2)}
  have hbad (k : κ) : volume (bad k) = 0 :=
    referenceNormalSprayGlobalFamily_kernelGraph_incidence_projection_null
      (I := I) f π R χ A slow (mark k) angle r₀ r₁ (τ k) (ν k) (p₀ k)
      (hB k) (D k) (hD k) (hs k) (hv k) (Oγ k) (hO k) (γ k) (hγ k) (hdim k)
  have hopen : IsOpen (e '' P) := e.toHomeomorph.isOpenMap P hP
  obtain ⟨v, hvP, hav⟩ :=
    CriticalEmbedding.Coefficients.Continuation.existsAvoidingCountableNull
      (e '' P) (hopen.measure_pos volume (hne.image e)) bad hbad
  obtain ⟨q, hq, rfl⟩ := hvP
  refine ⟨q, hq, ?_⟩
  intro k x t hDqx hOqxt heq
  exact hav k ⟨(q, x, t), ⟨hDqx, hOqxt, heq⟩, rfl⟩

end CriticalEmbedding.Stress
