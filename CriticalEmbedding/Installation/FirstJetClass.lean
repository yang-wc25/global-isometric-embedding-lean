import GlobalEmbedding.Paper.FrameProjectionGap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Numerical low-data classes for the installation, TeX 2225–2249 and 2312–2414.
The bounds and spaces are fixed before choosing any graph. Compactness is
proved for actual linear-map and raw-jet values, without putting a topology
on the space of graphs. Identifying the jets of the installed graph and
proving their membership are separate geometric obligations.
-/

noncomputable section

namespace CriticalEmbedding.Installation.FirstJetClass

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F]

section NumericalClass

variable [NormedSpace ℝ F]

/-- First arrays with a prescribed upper bound and a coercivity floor. -/
def firstJets (B a : ℝ) : Set (E →L[ℝ] F) :=
  {T | ‖T‖ ≤ B ∧ ∀ v, a * ‖v‖ ≤ ‖T v‖}

/-- The all-directions condition is an intersection of closed scalar tests.
It needs neither a sphere parametrization nor positive dimension. -/
theorem isClosed_firstJets (B a : ℝ) : IsClosed (firstJets (E := E) (F := F) B a) := by
  have upper : IsClosed {T : E →L[ℝ] F | ‖T‖ ≤ B} := isClosed_le continuous_norm continuous_const
  have lower (v : E) : IsClosed {T : E →L[ℝ] F | a * ‖v‖ ≤ ‖T v‖} :=
    isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ F v).continuous.norm)
  simpa only [firstJets, ofPred_and, ofPred_forall] using upper.inter (isClosed_iInter lower)

/-- An operator perturbation of size `δ` changes both numerical sides of
the first-jet class by at most `δ`. -/
theorem mem_firstJets_of_perturbation {B a δ : ℝ} {T S : E →L[ℝ] F}
    (hT : T ∈ firstJets B a) (hd : ‖T - S‖ ≤ δ) : S ∈ firstJets (B + δ) (a - δ) := by
  constructor
  · have h := norm_sub_norm_le S T
    rw [norm_sub_rev S T] at h
    linarith [hT.1]
  · intro v
    have hv : ‖T v - S v‖ ≤ δ * ‖v‖ :=
      ((T - S).le_opNorm v).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
    rw [sub_mul]
    linarith [hT.2 v, norm_sub_norm_le (T v) (S v)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Compactness includes inconsistent numerical bounds and zero-dimensional
source or target. -/
theorem isCompact_firstJets (B a : ℝ) : IsCompact (firstJets (E := E) (F := F) B a) := by
  apply (isCompact_closedBall (0 : E →L[ℝ] F) B).of_isClosed_subset (isClosed_firstJets B a)
  intro T hT
  simpa only [Metric.mem_closedBall, dist_zero_right] using hT.1

variable {ι : Type*} {J : ι → Type*} [∀ j, NormedAddCommGroup (J j)]

/-- A first array together with independently bounded raw-jet coordinates.
The finite list in an entry grade is one instance of the product. -/
def recordBox (B a : ℝ) (ceiling : ι → ℝ) : Set ((E →L[ℝ] F) × ((j : ι) → J j)) :=
  firstJets B a ×ˢ univ.pi (fun j => closedBall (0 : J j) (ceiling j))

/-- The closed lower inequalities use continuity only on the record box.
In particular, reads involving inverse pivots need not be continuous at
singular operators outside it. Use these compact sets as the model guards
of the finite angular menu. -/
theorem isCompact_recordGuard [∀ j, ProperSpace (J j)] {κ : Type*}
    (B a : ℝ) (ceiling : ι → ℝ) (lower : κ → ℝ)
    (read : ((E →L[ℝ] F) × ((j : ι) → J j)) → κ → ℝ)
    (hread : ∀ k, ContinuousOn (fun x => read x k) (recordBox B a ceiling)) :
    IsCompact (recordBox B a ceiling ∩ {x | ∀ k, lower k ≤ read x k}) := by
  have hbox : IsCompact (recordBox (E := E) (F := F) (J := J) B a ceiling) :=
    (isCompact_firstJets B a).prod (isCompact_univ_pi fun j => isCompact_closedBall (0 : J j) _)
  have hcont : ContinuousOn read (recordBox B a ceiling) := continuousOn_pi.mpr hread
  have hlevels : IsClosed (univ.pi fun k => Ici (lower k)) :=
    isClosed_set_pi fun _ _ => isClosed_Ici
  have hclosed := hcont.preimage_isClosed_of_isClosed hbox.isClosed hlevels
  apply hbox.of_isClosed_subset _ inter_subset_left
  have hpre : read ⁻¹' (univ.pi fun k => Ici (lower k)) = {x | ∀ k, lower k ≤ read x k} := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_Ici, mem_ofPred_eq]
  rwa [hpre] at hclosed

end NumericalClass

section NormalProjection

variable [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- On a class with a fixed positive first-jet floor, the true normal
projection varies Lipschitz-continuously in operator norm. Both constants
in the two-frame estimate are the same prescribed floor. -/
theorem normalProjection_lipschitzOn (B a : ℝ) (ha : 0 < a) :
    LipschitzOnWith (Real.toNNReal (2 / a))
      (fun T : E →L[ℝ] F => (LinearMap.range T.toLinearMap)ᗮ.starProjection)
      (firstJets B a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro T hT S hS
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (div_nonneg zero_le_two ha.le)]
  calc
    _ ≤ ‖S - T‖ * (1 / a + 1 / a) :=
      GlobalEmbedding.Paper.frame_normal_projection_gap S T a a ha ha hS.2 hT.2
    _ = (2 / a) * ‖T - S‖ := by rw [norm_sub_rev S T]; ring

end NormalProjection

#print axioms isClosed_firstJets
#print axioms mem_firstJets_of_perturbation
#print axioms isCompact_firstJets
#print axioms isCompact_recordGuard
#print axioms normalProjection_lipschitzOn

end CriticalEmbedding.Installation.FirstJetClass
