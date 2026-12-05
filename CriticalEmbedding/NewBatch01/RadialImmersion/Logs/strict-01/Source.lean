import CriticalEmbedding.NewBatch01.UnitImmersion.Gram

/-!
# The actual positive-radius Gram chart has a smooth split derivative
-/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual positive-radius extension of a Gram-unit chart retains a smooth
ambient left inverse and the original mixed-stress readings. -/
theorem mixedStress_gram_radial_immersion_at
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z) (u : Z) (r : ℝ) (hr : 0 < r)
    (hσ : ContDiffAt ℝ ∞ σ u) (hΨ : ContDiffAt ℝ ∞ Ψ (σ u))
    (hleft : Ψ ∘ σ =ᶠ[𝓝 u] id) :
    let ξ := fun w => e (1, σ w)
    let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun ζ : StrongDual ℝ V => (Real.sqrt (G ζ), Ψ (π ζ))
    (∀ t : ℝ, 0 < t → ∀ z : Z, Λ (χ (t,z)) = (t, Ψ (σ z))) ∧
      ContDiffAt ℝ ∞ χ (r,u) ∧ ContDiffAt ℝ ∞ Λ (χ (r,u)) ∧
      (Λ ∘ χ =ᶠ[𝓝 (r,u)] id) ∧
      (fderiv ℝ Λ (χ (r,u))).comp (fderiv ℝ χ (r,u)) =
        ContinuousLinearMap.id ℝ (ℝ × Z) ∧
      Function.Injective (fderiv ℝ χ (r,u)) ∧
      G (χ (r,u)) = r ^ 2 ∧
      (mixedStressPencil j C (χ (r,u))).ker = (mixedStressPencil j C (ξ u)).ker ∧
      ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
        Q (χ (r,u)) = (r ^ 2 * (G (ξ u))⁻¹) * Q (ξ u) := by
  let ξ : Z → StrongDual ℝ V := fun w => e (1, σ w)
  let a : Z → ℝ := fun w => (Real.sqrt (G (ξ w)))⁻¹
  let ν : Z → StrongDual ℝ V := fun w => a w • ξ w
  let χ : ℝ × Z → StrongDual ℝ V := fun w => w.1 • ν w.2
  let π : StrongDual ℝ V → P := fun ζ => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
  let Λ : StrongDual ℝ V → ℝ × Z := fun ζ => (Real.sqrt (G ζ), Ψ (π ζ))
  have hvalues (z : Z) := mixedStress_gram_unit_readings j C e G hG (σ z)
  have hpos (z : Z) : 0 < G (ξ z) := (hvalues z).1
  have hunit (z : Z) : G (ν z) = 1 := (hvalues z).2.1
  have ha (z : Z) : a z ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (hpos z))).ne'
  have hcoord (t : ℝ) (z : Z) : e.symm (χ (t,z)) = (t * a z) • (1, σ z) := by
    change e.symm (t • (a z • e (1, σ z))) = (t * a z) • (1, σ z)
    rw [smul_smul, map_smul, e.symm_apply_apply]
  have hπχ (t : ℝ) (ht : t ≠ 0) (z : Z) : π (χ (t,z)) = σ z := by
    change ((e.symm (χ (t,z))).1)⁻¹ • (e.symm (χ (t,z))).2 = σ z
    rw [hcoord]
    change ((t * a z) * 1)⁻¹ • ((t * a z) • σ z) = σ z
    simpa only [mul_one] using inv_smul_smul₀ (mul_ne_zero ht (ha z)) (σ z)
  have hGχ (t : ℝ) (z : Z) : G (χ (t,z)) = t ^ 2 := by
    change G (t • ν z) = t ^ 2
    simp only [G.map_smul, hunit, smul_eq_mul, mul_one, pow_two]
  have hread (t : ℝ) (ht : 0 < t) (z : Z) : Λ (χ (t,z)) = (t, Ψ (σ z)) := by
    apply Prod.ext
    · change Real.sqrt (G (χ (t,z))) = t
      rw [hGχ, Real.sqrt_sq ht.le]
    · change Ψ (π (χ (t,z))) = Ψ (σ z)
      rw [hπχ t ht.ne' z]
  have hξ : ContDiffAt ℝ ∞ ξ u :=
    e.contDiff.contDiffAt.comp u (contDiffAt_const.prodMk hσ)
  have hq : ContDiffAt ℝ ∞ (fun z => G (ξ z)) u :=
    (analyticAt_quadratic_of_finiteDimensional G (ξ u)).contDiffAt.comp u hξ
  have hsqrt : ContDiffAt ℝ ∞ (fun z => Real.sqrt (G (ξ z))) u :=
    hq.sqrt (hpos u).ne'
  have hν : ContDiffAt ℝ ∞ ν u :=
    (hsqrt.inv (Real.sqrt_pos.mpr (hpos u)).ne').smul hξ
  have hχ : ContDiffAt ℝ ∞ χ (r,u) :=
    contDiffAt_fst.smul (hν.comp (r,u) contDiffAt_snd)
  have hfst : ContDiffAt ℝ ∞ (fun ζ : StrongDual ℝ V => (e.symm ζ).1) (χ (r,u)) :=
    (ContinuousLinearMap.fst ℝ ℝ P).contDiff.contDiffAt.comp (χ (r,u))
      e.symm.contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ ∞ (fun ζ : StrongDual ℝ V => (e.symm ζ).2) (χ (r,u)) :=
    (ContinuousLinearMap.snd ℝ ℝ P).contDiff.contDiffAt.comp (χ (r,u))
      e.symm.contDiff.contDiffAt
  have hnonzero : (e.symm (χ (r,u))).1 ≠ 0 := by
    rw [hcoord]
    change (r * a u) * 1 ≠ 0
    simpa only [mul_one] using mul_ne_zero hr.ne' (ha u)
  have hπ : ContDiffAt ℝ ∞ π (χ (r,u)) := (hfst.inv hnonzero).smul hsnd
  have hΨ' : ContDiffAt ℝ ∞ Ψ (π (χ (r,u))) := by
    rw [hπχ r hr.ne' u]
    exact hΨ
  have hΩ : ContDiffAt ℝ ∞ (Ψ ∘ π) (χ (r,u)) := hΨ'.comp (χ (r,u)) hπ
  have hGχne : G (χ (r,u)) ≠ 0 := by
    rw [hGχ]
    exact pow_ne_zero 2 hr.ne'
  have hρ : ContDiffAt ℝ ∞ (fun ζ : StrongDual ℝ V => Real.sqrt (G ζ)) (χ (r,u)) :=
    (show ContDiffAt ℝ ∞ (fun ζ : StrongDual ℝ V => G ζ) (χ (r,u)) from
      (analyticAt_quadratic_of_finiteDimensional G (χ (r,u))).contDiffAt).sqrt hGχne
  have hΛ : ContDiffAt ℝ ∞ Λ (χ (r,u)) := hρ.prodMk hΩ
  have hposopen : IsOpen {w : ℝ × Z | 0 < w.1} := isOpen_lt continuous_const continuous_fst
  have hrnear : ∀ᶠ w : ℝ × Z in 𝓝 (r,u), 0 < w.1 := hposopen.mem_nhds hr
  have hleftnear : ∀ᶠ w : ℝ × Z in 𝓝 (r,u), Ψ (σ w.2) = w.2 :=
    hleft.comp_tendsto (continuous_snd.tendsto (r,u))
  have hnear : Λ ∘ χ =ᶠ[𝓝 (r,u)] id := by
    filter_upwards [hrnear, hleftnear] with w hw hwleft
    rcases w with ⟨t,z⟩
    change Λ (χ (t,z)) = (t,z)
    rw [hread t hw z]
    exact Prod.ext rfl hwleft
  have hsplit : (fderiv ℝ Λ (χ (r,u))).comp (fderiv ℝ χ (r,u)) =
      ContinuousLinearMap.id ℝ (ℝ × Z) :=
    (fderiv_comp (r,u) (hΛ.differentiableAt (by simp)) (hχ.differentiableAt (by simp))).symm.trans
      ((hnear.fderiv_eq (𝕜 := ℝ)).trans fderiv_id)
  have hinj : Function.Injective (fderiv ℝ χ (r,u)) := by
    have hback : Function.LeftInverse (fderiv ℝ Λ (χ (r,u))) (fderiv ℝ χ (r,u)) :=
      fun w => congrArg (fun A : (ℝ × Z) →L[ℝ] (ℝ × Z) => A w) hsplit
    exact hback.injective
  have hker : (mixedStressPencil j C (χ (r,u))).ker = (mixedStressPencil j C (ν u)).ker := by
    change ((mixedStressAngularPencil j C) (r • ν u)).ker = ((mixedStressAngularPencil j C) (ν u)).ker
    rw [map_smul]
    ext b
    change r • (mixedStressAngularPencil j C (ν u) b) = 0 ↔ mixedStressAngularPencil j C (ν u) b = 0
    exact smul_eq_zero_iff_right hr.ne'
  refine ⟨hread, hχ, hΛ, hnear, hsplit, hinj, hGχ r u,
    hker.trans (hvalues u).2.2.1, ?_⟩
  intro Q
  change Q (r • ν u) = (r ^ 2 * (G (ξ u))⁻¹) * Q (ξ u)
  rw [Q.map_smul, smul_eq_mul, (hvalues u).2.2.2 Q]
  ring

end CriticalEmbedding.NewBatch01
