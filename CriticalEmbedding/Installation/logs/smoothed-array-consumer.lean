import CriticalEmbedding.Installation.SmoothedArray

open MeasureTheory Set Filter
open scoped ContDiff Topology
open CriticalEmbedding CriticalEmbedding.Installation Convergence.Smoothing
open ShapeArray ShapeResponse FirstJetClass PolarGap

#print axioms SmoothedArray.exists_uniform_smoothed_array_radius

noncomputable section
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local notation "Xn" => EuclideanSpace ℝ (Fin n)

example {ι : Type} (s : Finset ι) (B a R ε : ℝ) (ha : 0 < a) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ r > 0, ∀ (m : ℕ) (b : ℝ), 0 < b →
      ∀ (f u : Xn → F) (U V : Set Xn), IsOpen U → IsOpen V →
      ContDiffOn ℝ 3 f U → ContDiffOn ℝ ∞ u V →
      (∀ x ∈ U, ∀ y ∈ tsupport (smoothingKernel n m), x-b • y ∈ V) →
      (∀ j ≤ 3, ∀ z ∈ V, ‖iteratedFDeriv ℝ j u z‖ ≤ r) →
      ∀ x ∈ U, fderiv ℝ f x ∈ firstJets B a →
        ‖iteratedFDeriv ℝ 2 f x‖ ≤ R → ‖iteratedFDeriv ℝ 3 f x‖ ≤ R →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ ν : ι → Xn → F,
      (∀ i ∈ s, DifferentiableAt ℝ (ν i) x ∧
        (∀ᶠ y in 𝓝 x, ν i y ∈ firstJetNormal (fderiv ℝ f y)) ∧
        ‖ν i x‖ ≤ R ∧ ‖fderiv ℝ (ν i) x‖ ≤ R) →
      let W := nativeConvolution volume (smoothingKernel n m) b u
      firstNorm (actualArray s f W μ ν (fun j : Fin 0 => j.elim0)) x < ε := by
  obtain ⟨K,_,h⟩ := SmoothedArray.exists_uniform_smoothed_array_radius (n := n) (F := F) s B a R ha hR
  let r := min (1/2 : ℝ) (min (a/12) (ε/(8*K)))
  obtain ⟨hr,_,harray⟩ := h ε hε
  refine ⟨r,hr,?_⟩
  intro m b hb f u U V hU hV hf hu hbuf hc x hx hfx h₂ h₃ μ hμ hμ1 ν hν W
  exact (harray (Fin 0) m b hb f u U V hU hV hf hu hbuf hc x hx hfx h₂ h₃ μ hμ hμ1
    ν (fun j : Fin 0 => j.elim0) hν (fun j => j.elim0)).2.2.2.2
