module

public import CriticalEmbedding.NewBatch01.AnalyticRankCone
public import CriticalEmbedding.NewBatch01.ProjectiveQuadratic

/-!
# The original homogeneous quadratic on an opened ordinary Schur patch

This assembles the literal low-rank matrix cone, the single analytic coordinate
map, and the same original homogeneous quadratic. The analytic Schur chart and
its invertible derivative are geometric inputs; they are not constructed here.
-/

public noncomputable section

open Set Filter Topology
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Real analyticity is produced from the continuous polarization. -/
theorem analyticAt_quadratic_of_finiteDimensional (Q : QuadraticForm ℝ F) (x : F) :
    AnalyticAt ℝ Q x := by
  let B : F →L[ℝ] F →L[ℝ] ℝ := Q.polarBilin.toContinuousBilinearMap
  have hfun : (Q : F → ℝ) = fun y => (1 / 2 : ℝ) * B y y := by
    funext y
    change Q y = (1 / 2 : ℝ) * QuadraticMap.polar Q y y
    rw [QuadraticMap.polar_self, two_nsmul]
    ring
  rw [hfun]
  have hdiag : AnalyticAt ℝ (fun y : F => (y, y)) x := analyticAt_id.prod analyticAt_id
  have hb : AnalyticAt ℝ (fun y => B y y) x :=
    (B.analyticAt_bilinear (x, x)).comp_of_eq hdiag rfl
  exact (analyticAt_const (v := (1 / 2 : ℝ))).mul hb

/-- The quadratic nonvanishing test of TeX lines 1959–1965, conditional only on
the actual analytic Schur coordinates and their invertible derivative at the high
node. No connectedness of a real Stiefel manifold is an additional input. -/
theorem homogeneous_quadratic_eq_zero_of_ordinary_patch
    {r d : ℕ} {ρ δ : ℝ} (hr : 4 ≤ r) (hρ : 0 < ρ) (hδ : 0 < δ)
    (φ : SchurPoint r d → F) (A : SchurPoint r d ≃L[ℝ] F)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0) (h0 : φ 0 = 0)
    (hφan : AnalyticOnNhd ℝ φ (schurBall r d ρ δ))
    (Q : QuadraticForm ℝ (ℝ × F))
    {O : Set (SchurPoint r d)} (hO : IsOpen O)
    (hne : ∃ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2)
    (hz : ∀ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2 → Q (1, φ x) = 0) :
    Q = 0 := by
  have hq : AnalyticOnNhd ℝ (fun x => Q (1, φ x)) (schurBall r d ρ δ) := by
    intro x hx
    have hp : AnalyticAt ℝ (fun z : SchurPoint r d => ((1 : ℝ), φ z)) x :=
      analyticAt_const.prod (hφan x hx)
    exact (analyticAt_quadratic_of_finiteDimensional Q (1, φ x)).comp_of_eq hp rfl
  have hball0 : (0 : SchurPoint r d) ∈ schurBall r d ρ δ := by
    change ‖(0 : Matrix (Fin r) (Fin r) ℝ)‖ < ρ ∧ ‖(0 : Fin d → ℝ)‖ < δ
    simpa using And.intro hρ hδ
  apply homogeneous_quadratic_eq_zero_on_schur_coordinate_germ hr φ A hφ h0
    (schurBall r d ρ δ) (isOpen_schurBall r d ρ δ) hball0 Q
  exact analytic_zero_on_schurCone_of_ordinary_patch hρ hδ (fun x => Q (1, φ x))
    hq hO hne hz

/-- A nonzero original quadratic has a nonzero reading on every nonempty open
ordinary patch in those same realized Schur coordinates. -/
theorem exists_nonzero_quadratic_on_ordinary_patch
    {r d : ℕ} {ρ δ : ℝ} (hr : 4 ≤ r) (hρ : 0 < ρ) (hδ : 0 < δ)
    (φ : SchurPoint r d → F) (A : SchurPoint r d ≃L[ℝ] F)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0) (h0 : φ 0 = 0)
    (hφan : AnalyticOnNhd ℝ φ (schurBall r d ρ δ))
    (Q : QuadraticForm ℝ (ℝ × F)) (hQ : Q ≠ 0)
    {O : Set (SchurPoint r d)} (hO : IsOpen O)
    (hne : ∃ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2) :
    ∃ x ∈ O ∩ schurBall r d ρ δ, x.1.rank = r - 2 ∧ Q (1, φ x) ≠ 0 := by
  by_contra! hz
  exact hQ (homogeneous_quadratic_eq_zero_of_ordinary_patch hr hρ hδ φ A hφ h0 hφan Q
    hO hne (fun x hx hxr => hz x hx hxr))

end CriticalEmbedding.NewBatch01
