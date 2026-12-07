import CriticalEmbedding.NewBatch01.Continuation.PhysicalPencil
import CriticalEmbedding.NewBatch01.RankClosure

/-!
# Opening a signed high node to a prescribed exact corank

The parameter directions may belong to a proper real test plane. The
surjectivity used here is that of its actual kernel-to-cokernel derivative.
A fixed matrix of rank high minus requested corank is scaled in the
analytic Schur chart. The original operator rank identity computes the
kernel dimension along the resulting real analytic arc.
-/

noncomputable section
open Module Set Filter Topology GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch01
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.SignedPencils.P03

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Realize every smaller corank on the same allowed affine pencil. -/
theorem exact_corank_arc_of_transverse_square_pencil
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {j r : ℕ} (hr : r ≤ j) (B : V →L[ℝ] W) (hsquare : finrank ℝ V = finrank ℝ W)
    (hj : finrank ℝ B.ker = j) (D : P →L[ℝ] (V →L[ℝ] W))
    (hD : Function.Surjective ((rankQNormalBlock B).comp D)) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), finrank ℝ (B + D (γ t)).ker = r := by
  have hnull : finrank ℝ B.range + finrank ℝ B.ker = finrank ℝ V :=
    B.toLinearMap.finrank_range_add_finrank_ker
  have horth := B.range.finrank_add_finrank_orthogonal
  have hc : finrank ℝ B.rangeᗮ = j := by omega
  let b := finBasisOfFinrankEq ℝ B.ker hj
  let c := finBasisOfFinrankEq ℝ B.rangeᗮ hc
  let e := schurOperatorCoordinates B b c
  let K := fun x : P => e (rankQSchur B (B + D x))
  let T := e.toContinuousLinearMap.comp ((rankQNormalBlock B).comp D)
  obtain ⟨h0, ha, hd⟩ := actual_pencil_schur_data B b c D
  obtain ⟨_, φ, ε, hε, _, hφ₀, _, hφan, hright, _⟩ :=
    exists_analytic_submersion_chart K T h0 ha hd (e.surjective.comp hD)
  obtain ⟨a, _, _, hra⟩ := exists_continuous_rank_path (k := j - r)
    (0 : Matrix (Fin j) (Fin j) ℝ) (by simp) (Nat.sub_le j r)
  let M := a 1
  have hM : M.rank = j - r := hra 1 one_ne_zero
  let line : ℝ →L[ℝ] Matrix (Fin j) (Fin j) ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight M
  let z : ℝ →L[ℝ] Matrix (Fin j) (Fin j) ℝ × (Fin (finrank ℝ T.ker) → ℝ) := line.prod 0
  let γ := φ ∘ z
  have hγ₀ : γ 0 = 0 := by simp [γ, hφ₀]
  have hγ : AnalyticAt ℝ γ 0 :=
    (hφan 0 (Metric.mem_ball_self hε)).comp_of_eq (z.analyticAt 0) (map_zero z)
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), z t ∈ Metric.ball 0 ε :=
    z.continuous.continuousAt.eventually (by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε)
  let U := {x : P | (rankQBlockA B (B + D x)).IsInvertible}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((rankQBlockA_contDiff B).continuous.comp (continuous_const.add D.continuous))
  have hi : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hU₀ : (0 : P) ∈ U := by simpa [U] using hi
  have hpivot : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
    hγ.continuousAt.eventually (hU.mem_nhds (hγ₀.symm ▸ hU₀))
  refine ⟨γ, hγ₀, hγ, ?_⟩
  filter_upwards [hball.filter_mono nhdsWithin_le_nhds,
    hpivot.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hUγ ht₀
  have hblock : K (γ t) = t • M := congrArg Prod.fst (hright (z t) ht)
  have hsmall : (K (γ t)).rank = j - r := by
    rw [hblock, Matrix.rank_smul_of_mem_nonZeroDivisors M
      (mem_nonZeroDivisors_iff_ne_zero.mpr ht₀), hM]
  have hfull : finrank ℝ (B + D (γ t)).range = finrank ℝ B.range + (K (γ t)).rank :=
    actual_pencil_rank_eq_add_schur_matrix_rank B (B + D (γ t)) b c hUγ
  have hnull' : finrank ℝ (B + D (γ t)).range + finrank ℝ (B + D (γ t)).ker = finrank ℝ V :=
    (B + D (γ t)).toLinearMap.finrank_range_add_finrank_ker
  omega

variable {V S W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- From a real physical high node in the allowed angular slice and its
actual Schur derivative, produce a signed arc of exact-r directions. -/
theorem physical_signed_exact_corank_arc
    {k r : ℕ} (hr : r ≤ k) (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (ξ₀ : StrongDual ℝ V) (L : P →L[ℝ] StrongDual ℝ V) (τ : C.ker) (s : ℝ)
    (hsign : 0 < s * mixedStressPencil j C ξ₀ ξ₀ τ)
    (hhigh : finrank ℝ (mixedStressPencil j C ξ₀).ker = k)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C ξ₀)).comp
      ((mixedStressRieszPencil j C).comp L))) :
    ∃ γ : ℝ → P, γ 0 = 0 ∧ AnalyticAt ℝ γ 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      let ξ := ξ₀ + L (γ t)
      finrank ℝ (mixedStressPencil j C ξ).ker = r ∧
        0 < s * mixedStressPencil j C ξ ξ τ := by
  let B := mixedStressRieszPencil j C ξ₀
  let D := (mixedStressRieszPencil j C).comp L
  have hc : finrank ℝ C.range = finrank ℝ W := by
    rw [show C.range = ⊤ from LinearMap.range_eq_top.mpr hC, finrank_top]
  have hnull : finrank ℝ C.range + finrank ℝ C.ker = finrank ℝ S :=
    C.toLinearMap.finrank_range_add_finrank_ker
  let dualEquiv : Module.Dual ℝ V ≃ₗ[ℝ] StrongDual ℝ V := LinearMap.toContinuousLinearMap
  have hdual : finrank ℝ (StrongDual ℝ V) = finrank ℝ V :=
    dualEquiv.symm.finrank_eq.trans Subspace.dual_finrank_eq
  have hsquare : finrank ℝ (StrongDual ℝ V) = finrank ℝ C.ker := by omega
  have hk : finrank ℝ B.ker = k := by
    change finrank ℝ (mixedStressRieszPencil j C ξ₀).ker = k
    rw [mixedStressRieszPencil_ker, hhigh]
  obtain ⟨γ, hγ₀, hγ, hker⟩ :=
    exact_corank_arc_of_transverse_square_pencil hr B hsquare hk D hn
  let ξ := fun t : ℝ => ξ₀ + L (γ t)
  have hξ : ContinuousAt ξ 0 := continuousAt_const.add (L.continuous.continuousAt.comp hγ.continuousAt)
  have hξ₀ : ξ 0 = ξ₀ := by simp [ξ, hγ₀]
  have hscore : ContinuousAt (fun t : ℝ => s * mixedStressPencil j C (ξ t) (ξ t) τ) 0 := by
    have hlin : ContinuousAt (fun t : ℝ => mixedStressAngularPencil j C (ξ t)) 0 :=
      (mixedStressAngularPencil j C).continuous.continuousAt.comp hξ
    have hpencil : ContinuousAt (fun t : ℝ => mixedStressAngularPencil j C (ξ t) (ξ t)) 0 :=
      ContinuousAt.clm_apply (𝕜 := ℝ) (E := StrongDual ℝ V) (F := StrongDual ℝ C.ker) hlin hξ
    exact continuousAt_const.mul
      (ContinuousAt.clm_apply (𝕜 := ℝ) (E := C.ker) (F := ℝ) hpencil (continuousAt_const (y := τ)))
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s * mixedStressPencil j C (ξ t) (ξ t) τ :=
    hscore.eventually (Ioi_mem_nhds (show 0 < s * mixedStressPencil j C (ξ 0) (ξ 0) τ by rw [hξ₀]; exact hsign))
  refine ⟨γ, hγ₀, hγ, ?_⟩
  filter_upwards [hker, hpos.filter_mono nhdsWithin_le_nhds] with t ht hsign'
  refine ⟨?_, hsign'⟩
  change finrank ℝ (mixedStressPencil j C (ξ₀ + L (γ t))).ker = r
  rw [← mixedStressRieszPencil_ker, map_add]
  exact ht

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exact_corank_arc_of_transverse_square_pencil
#print axioms CriticalEmbedding.SignedPencils.P03.physical_signed_exact_corank_arc
