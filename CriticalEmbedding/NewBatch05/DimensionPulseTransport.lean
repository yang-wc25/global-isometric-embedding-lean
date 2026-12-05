import CriticalEmbedding.NewBatch05.ContinuousUnitTransport
import CriticalEmbedding.NewBatch05.RelativePullbackTransport

/-! # The line-complement transport on the whole pulse interval

The smooth compact zero slice has dimension `d`. The endpoint units may
vary continuously with the pulse in either direction, and take values in
the bundle pulled back from that slice. If the fiber rank is greater than
`d+1`, the isometry on the zero slice is produced by the two-line election.
Extending it over the interval yields one action on the actual pullback
and its true perpendicular spaces. The interval needs only its topology.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold unitInterval

namespace CriticalEmbedding.NewBatch05

variable {G A F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ,G) ∞ A] [T2Space A] [CompactSpace A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ F E]

private local instance pulseNormed {B : Type*} (f : B → A) (b : B) :
    NormedAddCommGroup ((f *ᵖ E) b) := inferInstanceAs (NormedAddCommGroup (E (f b)))

private local instance pulseInner {B : Type*} (f : B → A) (b : B) :
    InnerProductSpace ℝ ((f *ᵖ E) b) := inferInstanceAs (InnerProductSpace ℝ (E (f b)))

/-- Construct the zero-slice isometry and extend that same isometry to the
whole pullback cylinder. The dimension bound uses only the zero-slice base.
Both actions of the perpendicular homeomorphism agree with the corresponding
ambient fiberwise isometries. -/
theorem exists_dimension_pulse_complement_transport
    (u v : (z : A × I) → E z.1)
    (hu : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (u z)))
    (hv : Continuous (fun z : A × I =>
      TotalSpace.mk' F (E := (Prod.fst : A × I → A) *ᵖ E) z (v z)))
    (hnu : ∀ z, ‖u z‖ = 1) (hnv : ∀ z, ‖v z‖ = 1)
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ F) :
    let f : A × I → A := Prod.fst
    ∃ (Q₀ : (a : A) → E a ≃ₗᵢ[ℝ] E a) (Q : (z : A × I) → E z.1 ≃ₗᵢ[ℝ] E z.1),
      (∀ a, Q₀ a (u (a,0)) = v (a,0)) ∧
      (∀ a, Q (a,0) = Q₀ a) ∧ (∀ z, Q z (u z) = v z) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace F (f *ᵖ E) =>
        TotalSpace.mk' F (E := f *ᵖ E) z.proj ((Q z.proj).symm z.snd)) ∧
      ∃ Ψ : OrthogonalTotalSpace (F := F) (E := f *ᵖ E) u ≃ₜ
          OrthogonalTotalSpace (F := F) (E := f *ᵖ E) v,
        (∀ z, (Ψ z).val = TotalSpace.mk' F (E := f *ᵖ E) z.val.proj
          (Q z.val.proj z.val.snd)) ∧
        ∀ z, (Ψ.symm z).val = TotalSpace.mk' F (E := f *ᵖ E) z.val.proj
          ((Q z.val.proj).symm z.val.snd) := by
  intro f
  let : IsContinuousRiemannianBundle F E := by
    obtain ⟨g, hg, heq⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ F E).exists_contMDiff
    exact ⟨g, hg.continuous, heq⟩
  have hU₀ : Continuous (fun a => TotalSpace.mk' F a (u (a,0))) :=
    ((Pullback.continuous_lift F E f).comp hu).comp (continuous_id.prodMk continuous_const)
  have hV₀ : Continuous (fun a => TotalSpace.mk' F a (v (a,0))) :=
    ((Pullback.continuous_lift F E f).comp hv).comp (continuous_id.prodMk continuous_const)
  obtain ⟨Q₀, hsend₀, hforward₀, hreverse₀, _⟩ := exists_continuous_unit_complement_transport
    (fun a => u (a,0)) (fun a => v (a,0)) hU₀ hV₀ (fun a => hnu (a,0)) (fun a => hnv (a,0)) hdim
  obtain ⟨Q, hsend, hzero, hforward, hreverse⟩ := exists_interval_transport_extending_slice
    u v hu hv hnu hnv Q₀ hsend₀ hforward₀ hreverse₀
  exact ⟨Q₀, Q, hsend₀, hzero, hsend, hforward, hreverse,
    perpendicularBundleHomeomorph (F := F) (E := f *ᵖ E) u v Q hsend hforward hreverse,
    fun _ => rfl, fun _ => rfl⟩

#print axioms exists_dimension_pulse_complement_transport

end CriticalEmbedding.NewBatch05
