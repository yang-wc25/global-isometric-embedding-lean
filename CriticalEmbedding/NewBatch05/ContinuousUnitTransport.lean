import CriticalEmbedding.NewBatch05.HemisphereApproximation
import CriticalEmbedding.NewBatch05.TwoLineElection
import CriticalEmbedding.NewBatch05.TwoStepBridge

/-! # Transport between continuous unit sections

On a compact smooth manifold of dimension `d`, let `D` be a smooth real
Riemannian bundle whose model has rank strictly greater than `d+1`. Given
continuous unit sections `p` and `k`, construct a fiberwise isometry sending
`p` to `k`, continuous in both directions on the total space.

The construction uses smooth same-hemisphere approximants of each endpoint,
the simultaneous two-line election for these approximants with one parameter,
and the two ordered two-step transports with the elected unit as their common
endpoint. Restriction gives a homeomorphism of the true perpendicular spaces.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold

namespace CriticalEmbedding.NewBatch05

variable {G M S : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold 𝓘(ℝ,G) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {D : M → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, InnerProductSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace S D)] [FiberBundle S D] [VectorBundle ℝ S D]
  [ContMDiffVectorBundle ∞ S D 𝓘(ℝ,G)] [IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ S D]

/-- For the two actual continuous endpoints, one isometry sends the first
unit to the second and induces the displayed homeomorphism on perpendicular
spaces. The forward and inverse actions on the ambient total space are continuous. -/
theorem exists_continuous_unit_complement_transport (p k : (x : M) → D x)
    (hp : Continuous (fun x => TotalSpace.mk' S x (p x)))
    (hk : Continuous (fun x => TotalSpace.mk' S x (k x)))
    (hpu : ∀ x, ‖p x‖ = 1) (hku : ∀ x, ‖k x‖ = 1)
    (hdim : Module.finrank ℝ G + 1 < Module.finrank ℝ S) :
    ∃ Q : (x : M) → D x ≃ₗᵢ[ℝ] D x,
      (∀ x, Q x (p x) = k x) ∧
      Continuous (fun z : TotalSpace S D => TotalSpace.mk' S z.proj (Q z.proj z.snd)) ∧
      Continuous (fun z : TotalSpace S D => TotalSpace.mk' S z.proj ((Q z.proj).symm z.snd)) ∧
      ∃ Ψ : OrthogonalTotalSpace (F := S) p ≃ₜ OrthogonalTotalSpace (F := S) k,
        (∀ z, (Ψ z).val = TotalSpace.mk' S z.val.proj (Q z.val.proj z.val.snd)) ∧
        ∀ z, (Ψ.symm z).val = TotalSpace.mk' S z.val.proj ((Q z.val.proj).symm z.val.snd) := by
  let : IsContinuousRiemannianBundle S D := by
    obtain ⟨g, hg, heq⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle 𝓘(ℝ,G) ∞ S D).exists_contMDiff
    exact ⟨g, hg.continuous, heq⟩
  obtain ⟨p', hp', hp'u, hpp'⟩ := exists_smooth_unit_section_in_same_hemisphere
    (I := 𝓘(ℝ,G)) p hp hpu
  obtain ⟨k', hk', hk'u, hkk'⟩ := exists_smooth_unit_section_in_same_hemisphere
    (I := 𝓘(ℝ,G)) k hk hku
  obtain ⟨q, hq, hqu, hpq, hqk⟩ := exists_smooth_unit_section_avoiding_two_antipodes
    p' k' hp' hk' hp'u hk'u hdim
  have hpne (x : M) : p' x ≠ -p x := by
    intro h
    have hpos := hpp' x
    rw [h, inner_neg_right, inner_self_eq_one_of_norm_eq_one (hpu x)] at hpos
    linarith
  have hkne (x : M) : k x ≠ -k' x := by
    intro h
    have hpos := hkk' x
    rw [h, inner_neg_left, inner_self_eq_one_of_norm_eq_one (hk'u x)] at hpos
    linarith
  obtain ⟨U, hUsend, hU, hUi, _⟩ := exists_two_step_transport p p' q hp hp'.continuous hq.continuous
    hpu hp'u hqu hpne hpq
  obtain ⟨V, hVsend, hV, hVi, _⟩ := exists_two_step_transport q k' k hq.continuous hk'.continuous hk
    hqu hk'u hku hqk hkne
  let Q (x : M) := (U x).trans (V x)
  have hsend (x : M) : Q x (p x) = k x := by
    change V x (U x (p x)) = k x
    rw [hUsend, hVsend]
  have hf : Continuous (fun z : TotalSpace S D => TotalSpace.mk' S z.proj (Q z.proj z.snd)) :=
    hV.comp hU
  have hi : Continuous (fun z : TotalSpace S D => TotalSpace.mk' S z.proj ((Q z.proj).symm z.snd)) :=
    hUi.comp hVi
  exact ⟨Q, hsend, hf, hi, perpendicularBundleHomeomorph p k Q hsend hf hi, fun _ => rfl,
    fun _ => rfl⟩

#print axioms exists_continuous_unit_complement_transport

end CriticalEmbedding.NewBatch05
