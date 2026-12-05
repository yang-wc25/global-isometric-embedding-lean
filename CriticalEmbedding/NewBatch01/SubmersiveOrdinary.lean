module

public import CriticalEmbedding.NewBatch01.AnalyticSubmersion
public import CriticalEmbedding.NewBatch01.OrdinaryQuadratic

/-!
# The nonvanishing test in the original coordinates of a submersive Schur block

The neighborhood is selected before the open test patch or the quadratic. At an
ordinary point and at the resulting witness the rank is computed on the same
original matrix map, and the homogeneous quadratic is read in the original
projective affine chart.
-/

public noncomputable section

open Set Filter Topology Module
open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

theorem schurBall_same_eq_metricBall (r d : ℕ) (ε : ℝ) :
    schurBall r d ε ε = Metric.ball (0 : SchurPoint r d) ε := by
  ext z
  change (‖z.1‖ < ε ∧ ‖z.2‖ < ε) ↔ _
  simp [Metric.mem_ball, Prod.norm_def, max_lt_iff]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuine analytic submersion at the high node gives a neighborhood in its original
coordinates. Every nonempty ordinary patch in that neighborhood detects every nonzero
homogeneous ambient quadratic. -/
theorem exists_ordinary_test_neighborhood_of_analytic_submersion {r : ℕ} (hr : 4 ≤ r)
    (S : E → Matrix (Fin r) (Fin r) ℝ) (T : E →L[ℝ] Matrix (Fin r) (Fin r) ℝ)
    (h0 : S 0 = 0) (ha : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S T 0) (ht : Function.Surjective T) :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧
      ∀ (O : Set E), IsOpen O → (∃ x ∈ O ∩ U, (S x).rank = r - 2) →
        ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 →
          ∃ x ∈ O ∩ U, (S x).rank = r - 2 ∧ Q (1, x) ≠ 0 := by
  obtain ⟨A,φ,ε,hε,_,hφ0,hD,hφan,hR,hL⟩ :=
    exists_analytic_submersion_chart S T h0 ha hd ht
  let d := finrank ℝ T.ker
  let H : E → SchurPoint r d := fun x => (S x, (A x).2)
  let B := Metric.ball (0 : SchurPoint r d) ε
  let U := interior {x : E | H x ∈ B ∧ φ (H x) = x}
  have hH0 : H 0 = 0 := by simp [H,h0]
  have hHc : ContinuousAt H 0 := ha.continuousAt.prodMk A.continuous.continuousAt.snd
  have hHnear : ∀ᶠ x in 𝓝 0, H x ∈ B := by
    apply hHc
    rw [hH0]
    exact Metric.ball_mem_nhds _ hε
  have hU0 : 0 ∈ U := mem_interior_iff_mem_nhds.mpr (hHnear.and hL)
  refine ⟨U,isOpen_interior,hU0,?_⟩
  intro O hO hseed Q hQ
  let P := interior (φ ⁻¹' (O ∩ U))
  obtain ⟨x,hx,hrx⟩ := hseed
  have hxu : H x ∈ B ∧ φ (H x) = x := interior_subset (s := {y : E | H y ∈ B ∧ φ (H y) = y}) hx.2
  have hxP : H x ∈ P := by
    apply mem_interior_iff_mem_nhds.mpr
    apply (hφan (H x) hxu.1).continuousAt
    exact (hO.inter isOpen_interior).mem_nhds (hxu.2.symm ▸ hx)
  have hb := schurBall_same_eq_metricBall r d ε
  have hz := exists_nonzero_quadratic_on_ordinary_patch hr hε hε φ A.symm hD hφ0
    (hb.symm ▸ hφan) Q hQ isOpen_interior
    (O := P) ⟨H x, ⟨hxP, hb.symm ▸ hxu.1⟩, hrx⟩
  obtain ⟨z,hzP,hrz,hq⟩ := hz
  have hback := congrArg Prod.fst (hR z (hb ▸ hzP.2))
  refine ⟨φ z, interior_subset (s := φ ⁻¹' (O ∩ U)) hzP.1, ?_, hq⟩
  change S (φ z) = z.1 at hback
  rwa [hback]

end CriticalEmbedding.NewBatch01
