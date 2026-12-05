import CriticalEmbedding.NewBatch01.MovingPencil.Family
import Upgrade.RankQSchurDifferential

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1 Set
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D S V W P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxSynthPendingDepth 4 in
theorem exists_central_kernel_mixedStress_joint_schur_data
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] W)
    (p₀ : D) {O : Set D} (hO : IsOpen O) (hp₀ : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀)) :
    ∃ (c : KernelAtlasChart B (B p₀).ker p₀)
      (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker),
      c.domain ⊆ O ∧ c.inclusion p₀ = (B p₀).ker.subtypeL ∧
      c.coordinates = (B p₀).ker.orthogonalProjectionOnto ∧
      ContDiffOn ℝ ∞ L c.domain ∧ L p₀ = mixedStressRieszPencil j (B p₀) ∧
      (∀ p ∈ c.domain, ∀ ξ : StrongDual ℝ V,
        L p ξ = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (coordinatePencilOperator j ξ (c.inclusion p)) ∧
        (L p ξ).ker = (mixedStressPencil j (B p) ξ).ker) ∧
      ∀ (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V) (θ₀ : P),
        let M := fun w : D × P => L w.1 (e (1, w.2))
        let M₀ := M (p₀, θ₀)
        let Ω : Set (D × P) := (c.domain ×ˢ (Set.univ : Set P)) ∩
          M ⁻¹' {C | (rankQBlockA M₀ C).IsInvertible}
        let R := fun w : D × P => rankQSchur M₀ (M w)
        IsOpen Ω ∧ (p₀, θ₀) ∈ Ω ∧ ContDiffOn ℝ ∞ R Ω ∧
          ∀ (δp : D) (δθ : P), fderiv ℝ R (p₀, θ₀) (δp, δθ) =
            rankQNormalBlock M₀
              (((fderiv ℝ L p₀) δp) (e (1, θ₀)) + L p₀ (e (0, δθ))) := by
  obtain ⟨c, L, hcO, hinc, hproj, hL, hL₀, hphysical⟩ :=
    exists_smooth_central_kernel_mixedStress_family j B p₀ hO hp₀ hB honto
  refine ⟨c, L, hcO, hinc, hproj, hL, hL₀, hphysical, ?_⟩
  intro e θ₀
  let G := c.domain ×ˢ (Set.univ : Set P)
  let x₀ : D × P := (p₀, θ₀)
  let M := fun w : D × P => L w.1 (e (1, w.2))
  let M₀ := M x₀
  let T := {C | (rankQBlockA M₀ C).IsInvertible}
  let Ω := G ∩ M ⁻¹' T
  let R := fun w : D × P => rankQSchur M₀ (M w)
  have hG : IsOpen G := c.isOpen_domain.prod isOpen_univ
  have hx : x₀ ∈ G := ⟨c.center_mem, Set.mem_univ _⟩
  have hleft : ContDiffOn ℝ ∞ (fun w : D × P => L w.1) G :=
    hL.comp contDiffOn_fst (fun _ hw => hw.1)
  have hangle : ContDiffOn ℝ ∞ (fun w : D × P => e (1, w.2)) G :=
    e.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_const.prodMk contDiffOn_snd)
  have hM : ContDiffOn ℝ ∞ M G := hleft.clm_apply hangle
  have hT : IsOpen T := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (rankQBlockA_contDiff M₀).continuous
  have hΩ : IsOpen Ω := hM.continuousOn.isOpen_inter_preimage hG hT
  have h₀ : M₀ ∈ T := by
    change (rankQBlockA M₀ M₀).IsInvertible
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hR : ContDiffOn ℝ ∞ R Ω := by
    intro w hw
    exact (rankQSchur_contDiffAt M₀ (M w) hw.2).comp_contDiffWithinAt w
      ((hM.mono Set.inter_subset_left) w hw)
  refine ⟨hΩ, ⟨hx, h₀⟩, hR, ?_⟩
  intro δp δθ
  have dL := (hL.contDiffAt (c.isOpen_domain.mem_nhds c.center_mem)).differentiableAt
    (by simp)
  have dl : HasFDerivAt (fun w : D × P => L w.1)
      ((fderiv ℝ L p₀).comp (ContinuousLinearMap.fst ℝ D P)) x₀ :=
    dL.hasFDerivAt.comp x₀ hasFDerivAt_fst
  let J := (0 : D × P →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ D P)
  have dξ : HasFDerivAt (fun w : D × P => e (1, w.2)) (e.toContinuousLinearMap.comp J) x₀ :=
    e.toContinuousLinearMap.hasFDerivAt.comp x₀
      ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x₀).prodMk hasFDerivAt_snd)
  have dM := dl.clm_apply dξ
  have dR := (rankQSchur_hasFDerivAt_self M₀).comp x₀ dM
  change (fderiv ℝ R x₀) (δp, δθ) = _
  rw [show fderiv ℝ R x₀ = _ from dR.fderiv]
  change rankQNormalBlock M₀
    (L p₀ (e (0, δθ)) + ((fderiv ℝ L p₀) δp) (e (1, θ₀))) = _
  rw [add_comm]

end CriticalEmbedding.NewBatch01
