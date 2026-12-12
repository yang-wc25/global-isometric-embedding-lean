import CriticalEmbedding.NewBatch05.HeldKernelComparison
import CriticalEmbedding.NewBatch05.MetricBundleSmoothing

/-!
# Smooth comparison of the original full held kernels

The continuous comparison is constructed from the two actual full rows.
Its target metric is the restriction and pullback of the given ambient
metric. Smoothing is performed once and returns one selected family and
its same inverse, in the original kernel atlases.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff unitInterval

namespace CriticalEmbedding.NewBatch05

set_option autoImplicit false

private abbrev smoothHeldPulse {A : Type*} (E : A → Type*) :=
  (Prod.fst : A × I → A) *ᵖ E

section PullbackInstances

variable {A P : Type*} [TopologicalSpace A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {Z : A → Type*}
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)]
  [TopologicalSpace (TotalSpace P Z)] [FiberBundle P Z] [VectorBundle ℝ P Z]

private local instance smoothHeldPulseNormed (b : A × I) :
    NormedAddCommGroup (smoothHeldPulse Z b) :=
  inferInstanceAs (NormedAddCommGroup (Z b.1))

private local instance smoothHeldPulseSpace (b : A × I) :
    NormedSpace ℝ (smoothHeldPulse Z b) :=
  inferInstanceAs (NormedSpace ℝ (Z b.1))

private local instance smoothHeldPulseFiber : FiberBundle P (smoothHeldPulse Z) :=
  FiberBundle.pullback (B' := A × I) (F := P) (E := Z)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

private local instance smoothHeldPulseVector : VectorBundle ℝ P (smoothHeldPulse Z) :=
  VectorBundle.pullback (B' := A × I) (𝕜 := ℝ) (F := P) (E := Z)
    (⟨Prod.fst, continuous_fst⟩ : C(A × I, A))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [ChartedSpace G A] [ContMDiffVectorBundle ∞ P Z 𝓘(ℝ, G)]

private def smoothHeldProjection :
    ContMDiffMap (ModelWithCorners.prod 𝓘(ℝ, G) (𝓡∂ 1)) 𝓘(ℝ, G) (A × I) A ∞ :=
  ⟨Prod.fst, contMDiff_fst⟩

private local instance smoothHeldPulseSmooth :
    ContMDiffVectorBundle ∞ P (smoothHeldPulse Z)
      (ModelWithCorners.prod 𝓘(ℝ, G) (𝓡∂ 1)) :=
  ContMDiffVectorBundle.pullback P Z
    (ModelWithCorners.prod 𝓘(ℝ, G) (𝓡∂ 1)) (smoothHeldProjection (G := G) (A := A))

end PullbackInstances

attribute [local instance] smoothHeldPulseNormed smoothHeldPulseSpace
  smoothHeldPulseFiber smoothHeldPulseVector smoothHeldPulseSmooth

variable {G A F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ, G) ∞ A]
  [T2Space A] [CompactSpace A]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, G)] {q : ℕ}

local notation "IA" => 𝓘(ℝ, G)
local notation "IB" => ModelWithCorners.prod 𝓘(ℝ, G) (𝓡∂ 1)
local notation "Q" => EuclideanSpace ℝ (Fin q)
local notation "K" => EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ Q))

set_option backward.isDefEq.respectTransparency false in
/-- Construct one smooth full-kernel equivalence and its same inverse,
then package their literal actions as a total-space diffeomorphism. -/
theorem exists_smooth_held_kernel_comparison
    (g : ContMDiffRiemannianMetric IA ∞ F E)
    (H : (b : A × I) → smoothHeldPulse E b →L[ℝ] Q)
    (R : (a : A) → E a →L[ℝ] Q)
    (hH : ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, F →L[ℝ] Q)) ∞
      (fun b => TotalSpace.mk' (F →L[ℝ] Q) b (H b)))
    (hR : ContMDiff IA (ModelWithCorners.prod IA 𝓘(ℝ, F →L[ℝ] Q)) ∞
      (fun a => TotalSpace.mk' (F →L[ℝ] Q) a (R a)))
    (ho : ∀ b, Function.Surjective (H b)) (ro : ∀ a, Function.Surjective (R a))
    (hdim : Module.finrank ℝ G < Module.finrank ℝ F - q) :
    let AH := Phase1.bundleKernelPrebundle F Q IB (smoothHeldPulse E)
      (Bundle.Trivial (A × I) Q) H hH ho
    let AR := Phase1.bundleKernelPrebundle F Q IA E (Bundle.Trivial A Q) R hR ro
    let AH₂ := Phase1.euclideanModelPrebundle AH
    let AR₂ := Phase1.euclideanModelPrebundle AR
    letI := AH₂.totalSpaceTopology
    letI := AH₂.toFiberBundle
    letI := AH₂.toVectorBundle
    letI := AR₂.totalSpaceTopology
    letI := AR₂.toFiberBundle
    letI := AR₂.toVectorBundle
    let U : A × I → Type _ := fun b => (H b).ker
    let W : A → Type _ := fun a => (R a).ker
    ∃ S : (b : A × I) → U b ≃L[ℝ] W b.1,
      ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, K →L[ℝ] K)) ∞
        (fun b => TotalSpace.mk' (K →L[ℝ] K)
          (E := fun b => U b →L[ℝ] smoothHeldPulse W b) b (S b).toContinuousLinearMap) ∧
      ContMDiff IB (ModelWithCorners.prod IB 𝓘(ℝ, K →L[ℝ] K)) ∞
        (fun b => TotalSpace.mk' (K →L[ℝ] K)
          (E := fun b => smoothHeldPulse W b →L[ℝ] U b) b (S b).symm.toContinuousLinearMap) ∧
      ∃ Ψ : Diffeomorph (ModelWithCorners.prod IB 𝓘(ℝ, K))
          (ModelWithCorners.prod IB 𝓘(ℝ, K))
          (TotalSpace K U) (TotalSpace K (smoothHeldPulse W)) ∞,
        (∀ z, Ψ z = TotalSpace.mk' K (E := smoothHeldPulse W) z.proj (S z.proj z.snd)) ∧
        ∀ z, Ψ.symm z = TotalSpace.mk' K (E := U) z.proj ((S z.proj).symm z.snd) := by
  let AH := Phase1.bundleKernelPrebundle F Q IB (smoothHeldPulse E)
    (Bundle.Trivial (A × I) Q) H hH ho
  let AR := Phase1.bundleKernelPrebundle F Q IA E (Bundle.Trivial A Q) R hR ro
  let AH₂ := Phase1.euclideanModelPrebundle AH
  let AR₂ := Phase1.euclideanModelPrebundle AR
  let := AH₂.totalSpaceTopology
  let := AH₂.toFiberBundle
  let := AH₂.toVectorBundle
  let := AR₂.totalSpaceTopology
  let := AR₂.toFiberBundle
  let := AR₂.toVectorBundle
  let := Phase1.bundleKernelPrebundle_isContMDiff F Q IB (smoothHeldPulse E)
    (Bundle.Trivial (A × I) Q) H hH ho
  let := Phase1.euclideanModelPrebundle_isContMDiff IB AH (k := ∞)
  let := AH₂.contMDiffVectorBundle (n := ∞) IB
  let := Phase1.bundleKernelPrebundle_isContMDiff F Q IA E (Bundle.Trivial A Q) R hR ro
  let := Phase1.euclideanModelPrebundle_isContMDiff IA AR (k := ∞)
  let := AR₂.contMDiffVectorBundle (n := ∞) IA
  let gR := Phase1.euclideanHeldKernelMetric IA F Q E (Bundle.Trivial A Q) R hR ro g
  let gB : ContMDiffRiemannianMetric IB ∞ K
      (smoothHeldPulse (fun a => (R a).ker)) :=
    Phase1.pullbackRiemannianMetric gR (smoothHeldProjection (G := G) (A := A))
  obtain ⟨D, hD, _, _⟩ := exists_held_kernel_comparison
    (G := G) (F := F) (E := E) g H R hH hR ho ro hdim
  obtain ⟨S, hS, hSi, _, Ψ, hΨ, hΨi⟩ := exists_smooth_bundle_diffeomorph_of_metric
    («I» := IB) (F := K) («K» := K)
    (U := fun b => (H b).ker) (W := smoothHeldPulse (fun a => (R a).ker))
    gB.toContinuousRiemannianMetric D hD
  exact ⟨S, hS, hSi, Ψ, hΨ, hΨi⟩

#print axioms exists_smooth_held_kernel_comparison

end CriticalEmbedding.NewBatch05
