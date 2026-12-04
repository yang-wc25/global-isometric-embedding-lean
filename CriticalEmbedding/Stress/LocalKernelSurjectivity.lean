import CriticalEmbedding.Stress.KernelSurjectivityPersistence

/-! Uniform persistence on a compact marked base using individual local
models of the actual held and residual operators. No common global frame
for the source or residual bundle is required. -/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

section Algebra

variable {S H E S' H' E' : Type*}
  [AddCommGroup S] [Module ℝ S] [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup H'] [Module ℝ H'] [AddCommGroup E'] [Module ℝ E']

/-- Common source coordinates and separate coordinates for the two named
output spaces preserve joint surjectivity, hence surjectivity on the actual
held kernel. Orthogonality of the frame plays no role in this assertion. -/
theorem held_kernel_surjective_iff_in_coordinates
    (B : S →ₗ[ℝ] H) (C : S →ₗ[ℝ] E) (B' : S' →ₗ[ℝ] H') (C' : S' →ₗ[ℝ] E')
    (s : S ≃ₗ[ℝ] S') (h : H ≃ₗ[ℝ] H') (t : E ≃ₗ[ℝ] E')
    (hB : ∀ x, B' (s x) = h (B x)) (hC : ∀ x, C' (s x) = t (C x)) :
    (Function.Surjective B ∧ Function.Surjective (C.domRestrict B.ker)) ↔
      (Function.Surjective B' ∧ Function.Surjective (C'.domRestrict B'.ker)) := by
  rw [← surjective_prod_iff_held_kernel, ← surjective_prod_iff_held_kernel]
  constructor
  · rintro honto ⟨b, c⟩
    obtain ⟨x, hx⟩ := honto (h.symm b, t.symm c)
    have hb : B x = h.symm b := congrArg Prod.fst hx
    have hc : C x = t.symm c := congrArg Prod.snd hx
    refine ⟨s x, Prod.ext ?_ ?_⟩
    · change B' (s x) = b
      rw [hB, hb, h.apply_symm_apply]
    · change C' (s x) = c
      rw [hC, hc, t.apply_symm_apply]
  · rintro honto ⟨b, c⟩
    obtain ⟨x', hx⟩ := honto (h b, t c)
    obtain ⟨x, rfl⟩ := s.surjective x'
    refine ⟨x, Prod.ext ?_ ?_⟩
    · apply h.injective
      exact (hB x).symm.trans (congrArg Prod.fst hx)
    · apply t.injective
      exact (hC x).symm.trans (congrArg Prod.snd hx)

end Algebra

variable {P K : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  {V H E : P × K → Type*}
  [∀ z, AddCommGroup (V z)] [∀ z, Module ℝ (V z)]
  [∀ z, AddCommGroup (H z)] [∀ z, Module ℝ (H z)]
  [∀ z, AddCommGroup (E z)] [∀ z, Module ℝ (E z)]
  {Sₘ Hₘ Eₘ : K → Type*}
  [∀ k, NormedAddCommGroup (Sₘ k)] [∀ k, NormedSpace ℝ (Sₘ k)]
  [∀ k, NormedAddCommGroup (Hₘ k)] [∀ k, NormedSpace ℝ (Hₘ k)]
  [∀ k, FiniteDimensional ℝ (Hₘ k)]
  [∀ k, NormedAddCommGroup (Eₘ k)] [∀ k, NormedSpace ℝ (Eₘ k)]
  [∀ k, FiniteDimensional ℝ (Eₘ k)]

/-- At each initial mark, require continuous coordinate representatives only
at that point, and exact intertwining only in its neighborhood. Model spaces
may depend on the chosen anchor. The one baseline assumption is imposed on
the actual fibers. The neighborhood in the conclusion works for all marks. -/
theorem eventually_surjective_on_held_kernel_of_local_coordinates
    (B : (z : P × K) → V z →ₗ[ℝ] H z) (C : (z : P × K) → V z →ₗ[ℝ] E z)
    (Bₘ : (k : K) → P × K → Sₘ k →L[ℝ] Hₘ k)
    (Cₘ : (k : K) → P × K → Sₘ k →L[ℝ] Eₘ k)
    (p₀ : P) (hBₘ : ∀ k, ContinuousAt (Bₘ k) (p₀, k))
    (hCₘ : ∀ k, ContinuousAt (Cₘ k) (p₀, k))
    (hcharts : ∀ k, ∀ᶠ z in 𝓝 (p₀, k),
      ∃ (s : V z ≃ₗ[ℝ] Sₘ k) (h : H z ≃ₗ[ℝ] Hₘ k) (t : E z ≃ₗ[ℝ] Eₘ k),
        (∀ x, Bₘ k z (s x) = h (B z x)) ∧ (∀ x, Cₘ k z (s x) = t (C z x)))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧
      Function.Surjective ((C (p₀, k)).domRestrict (B (p₀, k)).ker)) :
    ∀ᶠ p in 𝓝 p₀, ∀ k, Function.Surjective (B (p, k)) ∧
      Function.Surjective ((C (p, k)).domRestrict (B (p, k)).ker) := by
  let good (z : P × K) :=
    Function.Surjective (B z) ∧ Function.Surjective ((C z).domRestrict (B z).ker)
  have hat (k : K) : ∀ᶠ z in 𝓝 (p₀, k), good z := by
    let F (z : P × K) := (Bₘ k z).prod (Cₘ k z)
    have heq : ∀ᶠ z in 𝓝 (p₀, k), good z ↔ Function.Surjective (F z) := by
      filter_upwards [hcharts k] with z hz
      obtain ⟨s, h, t, hB, hC⟩ := hz
      exact (held_kernel_surjective_iff_in_coordinates (B z) (C z)
        (Bₘ k z).toLinearMap (Cₘ k z).toLinearMap s h t hB hC).trans
        (surjective_prod_iff_held_kernel (Bₘ k z).toLinearMap (Cₘ k z).toLinearMap).symm
    have hbase : Function.Surjective (F (p₀, k)) := heq.self_of_nhds.mp (h₀ k)
    have hcont : ContinuousAt F (p₀, k) :=
      (ContinuousLinearMap.prodₗᵢ (E := Sₘ k) (F := Hₘ k) (G := Eₘ k) ℝ).continuous.continuousAt.comp
        ((hBₘ k).prodMk (hCₘ k))
    have ho : IsOpen {f : Sₘ k →L[ℝ] Hₘ k × Eₘ k | Function.Surjective f} :=
      isOpen_surjective_finite_target
    have hnear : ∀ᶠ z in 𝓝 (p₀, k), Function.Surjective (F z) :=
      hcont (ho.mem_nhds hbase)
    filter_upwards [heq, hnear] with z hz hsur
    exact hz.mpr hsur
  have hall : ∀ᶠ p in 𝓝 p₀, ∀ k ∈ (univ : Set K), good (p, k) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    exact fun k _ => hat k
  exact hall.mono fun p hp k => hp k (mem_univ k)

#print axioms held_kernel_surjective_iff_in_coordinates
#print axioms eventually_surjective_on_held_kernel_of_local_coordinates

end CriticalEmbedding.Stress
