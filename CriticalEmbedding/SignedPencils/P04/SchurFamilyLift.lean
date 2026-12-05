import CriticalEmbedding.NewBatch01.AnalyticSubmersion
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The same prescribed small Schur block is realized in the original chart.
The inverse of the accepted analytic coordinate completion is evaluated with
the free coordinates fixed to zero. -/

namespace CriticalEmbedding.SignedPencils.P04

open Filter Topology Module
open scoped ContDiff

/-- A smooth family of prescribed target values vanishing when the opening
scale is zero has a single smooth family of actual preimages near every
point of that central line. -/
theorem exists_smooth_schur_family_lift
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : E → F) (D : E →L[ℝ] F) (hS : S 0 = 0) (han : AnalyticAt ℝ S 0)
    (hd : HasFDerivAt S D 0) (honto : Function.Surjective D)
    (Z : ℝ × ℝ → F) (hZ : ContDiff ℝ ∞ Z) (hz : ∀ t, Z (0,t) = 0) :
    ∃ ψ : ℝ × ℝ → E, (∀ t, ψ (0,t) = 0) ∧
      ∀ t : ℝ, ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), ContDiffAt ℝ ∞ ψ p ∧ S (ψ p) = Z p := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨A,φ,ε,hε,_,hφ,_,hAn,hR,_⟩ :=
    NewBatch01.exists_analytic_submersion_chart S D hS han hd honto
  let lift (p : ℝ × ℝ) := (Z p, (0 : Fin (finrank ℝ D.ker) → ℝ))
  have hbase (t : ℝ) : lift (0,t) = 0 := by simp [lift,hz]
  have hls : ContDiff ℝ ∞ lift := hZ.prodMk contDiff_const
  refine ⟨φ ∘ lift,fun t => by simpa only [Function.comp_apply,hbase] using hφ,?_⟩
  intro t
  have hnear : ∀ᶠ p in 𝓝 ((0,t) : ℝ × ℝ), lift p ∈ Metric.ball 0 ε :=
    hls.continuous.continuousAt.tendsto.eventually (by rw [hbase]; exact Metric.ball_mem_nhds 0 hε)
  filter_upwards [hnear] with p hp
  exact ⟨(hAn (lift p) hp).contDiffAt.comp p hls.contDiffAt, congrArg Prod.fst (hR _ hp)⟩

#print axioms exists_smooth_schur_family_lift

end CriticalEmbedding.SignedPencils.P04
