import CriticalEmbedding.Installation.NativeCircleJets
import CriticalEmbedding.Convergence.Smoothing.TensorJetEvaluation

/-! # Full bilinear metric jets of the native circle

The two tangent slots are bundled before differentiating the actual
metric discrepancy. The operator norm includes all spatial derivative
directions and both metric inputs.
-/

noncomputable section
open Filter Manifold
open scoped Topology ContDiff
open CriticalEmbedding.Installation.DonorGramJets CriticalEmbedding.Installation.NormalStrain
open CriticalEmbedding.Installation.NativeCircleStage CriticalEmbedding.Installation.NativeCircleJets
open CriticalEmbedding.Installation.NativeCircleRowJets CriticalEmbedding.Convergence.Smoothing

namespace CriticalEmbedding.Installation.NativeCircleTensor

variable {n N : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin N)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (D →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (D →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance
private local instance pullNorm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup ((D →L[ℝ] G) →L[ℝ] Form) := ContinuousLinearMap.toNormedAddCommGroup
private local instance pullSpace {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ ((D →L[ℝ] G) →L[ℝ] Form) := inferInstance

private def pull {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] G →L[ℝ] ℝ) :
    (D →L[ℝ] G) →L[ℝ] (D →L[ℝ] G) →L[ℝ] Form :=
  ContinuousLinearMap.precompR D (ContinuousLinearMap.precompR D L).flip

/-- The same old and new chart maps determine the bilinear correction field.
The last term is the purchased covector square on the same true native phase. -/
def metricError (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x : D) : Form :=
  let F := P+circlePosition a θ e p μ
  let L := pull (n:=n) (innerSL ℝ (E:=V))
  let k := fderiv ℝ θ x
  L (fderiv ℝ F x) (fderiv ℝ F x) - L (fderiv ℝ P x) (fderiv ℝ P x) -
    (μ^2*(a x)^2) • pull (ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)) k k

theorem metricError_apply (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (x v w : D) :
    metricError P a θ e p μ x v w = purchasedError P a θ e p μ v w x := by
  have hg (F : D → V) : inner ℝ (fderiv ℝ F x v) (fderiv ℝ F x w) = coordinateGram F x v w :=
    ((fderiv ℝ F x).adjoint_inner_right v (fderiv ℝ F x w)).symm.trans (gramOperator_pair F x v w)
  change inner ℝ (fderiv ℝ (P+circlePosition a θ e p μ) x v) (fderiv ℝ (P+circlePosition a θ e p μ) x w) - inner ℝ (fderiv ℝ P x v) (fderiv ℝ P x w) -
    (μ^2*(a x)^2) * (fderiv ℝ θ x v * fderiv ℝ θ x w) = _
  rw [hg,hg]
  unfold purchasedError
  ring

theorem metricError_contDiffOn (J : ℕ) (O : Set D) (hO : IsOpen O)
    (P : D → V) (a θ : D → ℝ) (e p : D → V) (μ : ℝ) (hP : ContDiffOn ℝ (J+1 : ℕ) P O)
    (ha : ContDiffOn ℝ (J+1 : ℕ) a O) (hθ : ContDiffOn ℝ (J+1 : ℕ) θ O)
    (he : ContDiffOn ℝ (J+1 : ℕ) e O) (hp : ContDiffOn ℝ (J+1 : ℕ) p O) :
    ContDiffOn ℝ J (metricError P a θ e p μ) O := by
  let Z := circlePosition a θ e p μ
  have hz : ContDiffOn ℝ (J+1 : ℕ) Z O :=
    (contDiffOn_const.mul ha).smul ((hθ.cos.smul he).add (hθ.sin.smul hp))
  have g {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : G →L[ℝ] G →L[ℝ] ℝ)
      {f : D → G} (hf : ContDiffOn ℝ (J+1 : ℕ) f O) :
      ContDiffOn ℝ J (fun y => pull L (fderiv ℝ f y) (fderiv ℝ f y)) O := by
    have hd : ContDiffOn ℝ J (fderiv ℝ f) O := hf.fderiv_of_isOpen hO (by simp)
    exact ((pull L).contDiff.comp_contDiffOn hd).clm_apply hd
  have hJ : (J : ℕ∞ω) ≤ (J+1 : ℕ) := by simp
  exact ((g _ (hP.add hz)).sub (g _ hP)).sub
    ((contDiffOn_const.mul ((ha.of_le hJ).pow 2)).smul (g _ hθ))

/-- Dimension-free assembly from estimates on two unit vectors. This also
handles an empty tangent dimension and differentiates at order zero. -/
theorem norm_jet_of_unit_slots (f : D → Form) (J : ℕ) (O S : Set D) (hO : IsOpen O) (hSO : S ⊆ O)
    (hf : ContDiffOn ℝ J f O) (K : ℝ) (hK : 0 ≤ K)
    (hs : ∀ v w : D, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      WeightedJetBound J nativeScale S (fun y => f y v w) K) :
    WeightedJetBound J nativeScale S f K := by
  refine ⟨hK,?_⟩
  intro j hj x hx
  have hj' : (j : ℕ∞ω) ≤ J := by exact_mod_cast hj
  have hfx := (hf.contDiffAt (hO.mem_nhds (hSO hx))).of_le hj'
  simp only [one_pow, one_mul]
  apply ContinuousMultilinearMap.opNorm_le_bound hK
  intro m
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have ev := congrArg (fun A => A m) (bilinear_jet_coefficient hfx v w)
  change (iteratedFDeriv ℝ j (fun y => f y v w) x) m = (iteratedFDeriv ℝ j f x m) v w at ev
  rw [← ev]
  have hb : ‖iteratedFDeriv ℝ j (fun y => f y v w) x‖ ≤ K := by
    simpa [nativeScale] using (hs v w hv.le hw.le).2 j hj x hx
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hb (by positivity))

/-- The entire two-slot native metric and every spatial derivative share
one budget, chosen before all stage parameters and the old native graph. -/
theorem exists_uniform_metricError_jet_bound (J : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K > 0, ∀ (μ t old : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ old →
    ∀ (O S : Set D), IsOpen O → S ⊆ O → ∀ (P : D → V) (a θ : D → ℝ) (e p : D → V),
    ContDiffOn ℝ (J+2 : ℕ) P O → ContDiffOn ℝ (J+1 : ℕ) a O →
    ContDiffOn ℝ (J+1 : ℕ) θ O → ContDiffOn ℝ (J+1 : ℕ) e O → ContDiffOn ℝ (J+1 : ℕ) p O →
    (∀ x ∈ O, e x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ ∧
      p x ∈ (LinearMap.range (fderiv ℝ P x).toLinearMap)ᗮ) →
    (∀ x ∈ O, inner ℝ (e x) (e x) = 1 ∧ inner ℝ (p x) (p x) = 1 ∧ inner ℝ (e x) (p x) = 0) →
    WeightedJetBound J nativeScale S a R → WeightedJetBound J nativeScale S e R →
    WeightedJetBound J nativeScale S p R →
    WeightedJetBound J nativeScale S (fun y => Real.cos (θ y)) R →
    WeightedJetBound J nativeScale S (fun y => Real.sin (θ y)) R →
    positiveJets J S a (t*R) → positiveJets J S e (t*R) → positiveJets J S p (t*R) →
    positiveJets J S θ R →
    (∀ v w : D, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      WeightedJetBound J nativeScale S (pairedRow P e v w) (|μ| * old) ∧
      WeightedJetBound J nativeScale S (pairedRow P p v w) (|μ| * old)) →
    ContDiffOn ℝ J (metricError P a θ e p μ) O ∧
      WeightedJetBound J nativeScale S (metricError P a θ e p μ) (μ^2*K*(old+t)) := by
  obtain ⟨K,hK,h⟩ := exists_uniform_purchasedError_jet_bound (n:=n) (N:=N) J R hR
  refine ⟨K,hK,?_⟩
  intro μ t old ht ht1 ho O S hO hSO P a θ e p hP ha hθ he hp hn hf ba be bp bc bs da de dp dt hr
  have hP' : ContDiffOn ℝ (J+1 : ℕ) P O := hP.of_le (by exact_mod_cast (show J+1 ≤ J+2 by omega))
  have hs := metricError_contDiffOn J O hO P a θ e p μ hP' ha hθ he hp
  refine ⟨hs,norm_jet_of_unit_slots _ J O S hO hSO hs _ (by positivity) ?_⟩
  intro v w hv hw
  have br := hr v w hv hw
  have hb := h μ t old ht ht1 ho O S hO hSO P a θ e p hP ha hθ he hp hn hf
    ba be bp bc bs da de dp dt v w hv hw br.1 br.2
  simpa only [metricError_apply] using hb.2

end CriticalEmbedding.Installation.NativeCircleTensor
