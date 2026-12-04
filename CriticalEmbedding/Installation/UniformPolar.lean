import CriticalEmbedding.Installation.FirstJetClass
import CriticalEmbedding.Installation.PolarGap
import GlobalEmbedding.Paper.SmoothNormedFrameNormalProjection
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
TeX 2225–2249 and 2312–2414. Derivative bounds for the actual old-to-new
normal polar are chosen on a compact numerical class, before any installed
graph or positive defect amplitude is chosen. The class contains actual
linear maps and their small increments, not functions or chosen frames.
-/

noncomputable section

namespace CriticalEmbedding.Installation.UniformPolar

open Set Metric GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open PolarGap FirstJetClass
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The actual ambient extension of the old-to-new normal displacement. -/
def transportRemainder (p : (E →L[ℝ] F) × (E →L[ℝ] F)) : F →L[ℝ] F :=
  actualPolarOperator (firstJetNormal (p.1 + p.2)).starProjection
    (firstJetNormal p.1).starProjection - (firstJetNormal p.1).starProjection

omit [FiniteDimensional ℝ F] in
/-- The diagonal cancellation is an operator identity for every frame,
including singular frames. It supplies the tangential derivative cancellation. -/
@[simp] theorem transportRemainder_zero (A : E →L[ℝ] F) :
    transportRemainder (A, 0) = 0 := by
  have hPP : (firstJetNormal A).starProjection * (firstJetNormal A).starProjection =
      (firstJetNormal A).starProjection := (firstJetNormal A).isIdempotentElem_starProjection
  simp only [transportRemainder, add_zero, actualPolarOperator, sub_self,
    zero_pow (by decide : 2 ≠ 0), actualInvSqrt_zero, one_mul, hPP]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- An actual lower singular-value bound implies injectivity, also in
zero-dimensional domains. -/
theorem injective_of_lower (A : E →L[ℝ] F) (a : ℝ) (ha : 0 < a)
    (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖) : Function.Injective A := by
  intro u v huv
  have h := hA (u - v)
  rw [map_sub, huv, sub_self, norm_zero] at h
  have hn : ‖u - v‖ = 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Smoothness is proved on a genuine open neighborhood of the frame.
No smoothness of a separately selected normal frame is assumed. -/
theorem contDiffAt_normalProjection (A : E →L[ℝ] F) (a : ℝ)
    (ha : 0 < a) (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖) :
    ContDiffAt ℝ ∞ (fun T : E →L[ℝ] F => (firstJetNormal T).starProjection) A := by
  have hinj (T : E →L[ℝ] F) (hT : T ∈ ball A (a / 2)) : Function.Injective T := by
    have hd' : ‖T - A‖ < a / 2 := by simpa only [mem_ball, dist_eq_norm] using hT
    have hd : (1 : ℝ) * ‖T - A‖ ≤ a / 2 := by
      simpa only [one_mul] using hd'.le
    have hlow := perturbed_frame_lower A (T - A) a 1 zero_le_one hA hd
    have heq : A + (1 : ℝ) • (T - A) = T := by simp only [one_smul]; abel
    rw [heq] at hlow
    exact injective_of_lower T (a / 2) (half_pos ha) hlow
  have hs : ContDiffOn ℝ ∞ (fun T : E →L[ℝ] F => (firstJetNormal T).starProjection)
      (ball A (a / 2)) := smooth_normed_frame_normal_projection
    (fun T : E →L[ℝ] F => T) (contDiffOn_id (s := ball A (a / 2))) hinj
  exact (hs A (mem_ball_self (half_pos ha))).contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos ha)))

/-- Joint smoothness of the literal polar difference on the prescribed
coercive, small-increment class. It applies to the boundary of that class
because the smoothness conclusion is at the ambient point. -/
theorem contDiffAt_transportRemainder (A D : E →L[ℝ] F) (a : ℝ)
    (ha : 0 < a) (hA : ∀ v, a * ‖v‖ ≤ ‖A v‖) (hD : ‖D‖ ≤ a / 6) :
    ContDiffAt ℝ ∞ (transportRemainder (E := E) (F := F)) (A, D) := by
  have hsmall : (1 : ℝ) * ‖D‖ ≤ a / 2 := by nlinarith
  have hB : ∀ v, (a / 2) * ‖v‖ ≤ ‖(A + D) v‖ := by
    simpa only [one_smul] using perturbed_frame_lower A D a 1 zero_le_one hA hsmall
  have hP := (contDiffAt_normalProjection (A + D) (a / 2) (half_pos ha) hB).comp
    (A, D) (contDiffAt_fst.add contDiffAt_snd)
  have hR := (contDiffAt_normalProjection A a ha hA).comp (A, D) contDiffAt_fst
  have hgap : ‖(firstJetNormal (A + D)).starProjection -
      (firstJetNormal A).starProjection‖ < 1 := by
    have hg := normal_projection_gap A D a 1 ha zero_le_one hA hsmall
    simp only [one_smul, one_mul] at hg
    have hhalf : ‖D‖ * (3 / a) ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ (a / 6) * (3 / a) := mul_le_mul_of_nonneg_right hD (by positivity)
        _ = _ := by field_simp [ha.ne']; ring
    exact (hg.trans hhalf).trans_lt (by norm_num)
  exact ((contDiffAt_actualPolarPair
    ((firstJetNormal (A + D)).starProjection, (firstJetNormal A).starProjection)
    hgap).comp (A, D) (hP.prodMk hR)).sub hR

/-- One compact class is specified entirely by numerical constants. -/
def transportClass (B a : ℝ) : Set ((E →L[ℝ] F) × (E →L[ℝ] F)) :=
  firstJets B a ×ˢ closedBall 0 (a / 6)

theorem isCompact_transportClass (B a : ℝ) :
    IsCompact (transportClass (E := E) (F := F) B a) :=
  (isCompact_firstJets B a).prod (isCompact_closedBall 0 (a / 6))

/-- All finite derivative bounds are fixed before any actual first jet,
increment, graph, strength or defect scale is quantified. Empty numerical
classes are allowed; no compactness of a space of graphs is asserted. -/
theorem exists_uniform_transport_jet_bounds (B a : ℝ) (ha : 0 < a) :
    ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∀ j, ∀ p ∈ transportClass (E := E) (F := F) B a,
        ‖iteratedFDeriv ℝ j transportRemainder p‖ ≤ C j := by
  have hb (j : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ transportClass (E := E) (F := F) B a,
        ‖iteratedFDeriv ℝ j transportRemainder p‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ j (transportRemainder (E := E) (F := F)))
        (transportClass B a) := by
      intro p hp
      have hd : ‖p.2‖ ≤ a / 6 := by
        simpa only [mem_closedBall, dist_zero_right] using hp.2
      exact ((contDiffAt_transportRemainder p.1 p.2 a ha hp.1.2 hd).continuousAt_iteratedFDeriv
        (by simp)).continuousWithinAt
    have hb' : ∃ C : ℝ, ∀ p ∈ transportClass (E := E) (F := F) B a,
        ‖iteratedFDeriv ℝ j (transportRemainder (E := E) (F := F)) p‖ ≤ C :=
      (isCompact_transportClass (E := E) (F := F) B a).exists_bound_of_continuousOn
        (f := iteratedFDeriv ℝ j (transportRemainder (E := E) (F := F))) hc
    obtain ⟨C, hC⟩ := hb'
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro p hp
    exact (hC p hp).trans (le_max_left _ _)
  choose C hC hbound using hb
  exact ⟨C, hC, hbound⟩

#print axioms injective_of_lower
#print axioms transportRemainder_zero
#print axioms contDiffAt_normalProjection
#print axioms contDiffAt_transportRemainder
#print axioms isCompact_transportClass
#print axioms exists_uniform_transport_jet_bounds

end CriticalEmbedding.Installation.UniformPolar
