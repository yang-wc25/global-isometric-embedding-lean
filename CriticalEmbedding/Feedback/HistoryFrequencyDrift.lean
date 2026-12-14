import CriticalEmbedding.Convergence.PhysicalMaterialPhaseCollars

/-! # The cost of moving one physical frequency

Compare the true affine derivative with the registered owner letter
read through the same observer differential. Only the owner crossing
moves. Its cost uses the full span of the receiver and one flight.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Convergence.Smoothing Installation
variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype L] [CompactSpace M] [T2Space M]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

def historyDriftFee (A B T span fee value : ℝ) : ℝ :=
  (fee*(A+1)*span*B+value*B^2*span)*T

theorem history_frequency_drift {A B T span fee value u reach : ℝ}
    (bn : 0 ≤ B) (fnn : 0 ≤ fee) (sp : 0 ≤ span) (rn : 0 ≤ reach)
    (pos : 0 < u) (short : u ≤ 1)
    (atlas : BufferedScalarAtlas L n M) (window : L → Set M)
    (collar : MaterialPhaseCollar atlas window) (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (same : site.atlas = atlas) (paid : site.window = window)
    (o i j : L) (z c₁ c₂ : X) (seen : z ∈ site.obs o)
    (visit : (site.chart o).symm z ∈ site.window j)
    (η ξ : Cov) (offset : ℝ) :
    let ob := site.chart o
    let e := site.chart i
    let d := site.chart j
    let ref := d (e.symm c₁)
    let J := fderiv ℝ ((e : M → X) ∘ (ob.symm : X → M)) z
    let C := fderiv ℝ ((d : M → X) ∘ (ob.symm : X → M)) z
    let Z := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) c₁
    let phase := (collar.affine site.center site.scale j η offset).phase ∘ (ob.symm : X → M)
    let step := span*reach
    ‖J‖ ≤ T → dist c₂ ref ≤ A*step+step → ‖Z‖ ≤ B →
      ‖η.comp C-(ξ.comp Z).comp J‖ ≤ (‖η-ξ‖*B+‖ξ‖*(B^2*step))*‖J‖ →
      ‖ξ‖ ≤ value → ‖η-ξ‖ ≤ fee/u*dist c₂ ref →
      ‖ξ.comp Z‖ ≤ value*B ∧ ‖(ξ.comp Z).comp J‖ ≤ value*B*T ∧
      dist (fderiv ℝ phase z) ((ξ.comp Z).comp J) ≤
        historyDriftFee A B T span fee value * (reach/u) := by
  subst atlas
  subst window
  intro ob e d ref J C Z phase step chart travel crossing changeFee price drift
  have vn := (norm_nonneg _).trans price
  have localBound : ‖ξ.comp Z‖ ≤ value*B :=
    (ξ.opNorm_comp_le Z).trans (mul_le_mul price crossing (norm_nonneg _) vn)
  refine ⟨localBound,((ξ.comp Z).opNorm_comp_le J).trans
    (mul_le_mul localBound chart (norm_nonneg _) (mul_nonneg vn bn)),?_⟩
  have target : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ seen
  have germ := collar.affine_germ site.center site.scale j o η offset z target
    (interior_subset (collar.protects j visit))
  have exactPhase : fderiv ℝ phase z = η.comp C := germ.fderiv_eq.trans
    (materialAffinePhase_center_reading site.atlas site.center site.scale o j η offset z
      target (site.inside j visit))
  rw [dist_eq_norm,exactPhase]
  have sn : 0 ≤ step := mul_nonneg sp rn
  have displacement := drift.trans
    (mul_le_mul_of_nonneg_left travel (div_nonneg fnn pos.le))
  have widen : step ≤ step/u := (le_div_iff₀ pos).mpr (mul_le_of_le_one_right sn short)
  have variation := mul_le_mul price
    (mul_le_mul_of_nonneg_left widen (sq_nonneg B)) (mul_nonneg (sq_nonneg B) sn) vn
  have total := add_le_add (mul_le_mul_of_nonneg_right displacement bn) variation
  refine changeFee.trans ((mul_le_mul total chart (norm_nonneg _) (le_trans ?_ total)).trans_eq ?_)
  · exact add_nonneg (mul_nonneg (norm_nonneg _) bn)
      (mul_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) sn))
  · unfold step historyDriftFee
    ring

#print axioms historyDriftFee
#print axioms history_frequency_drift

end CriticalEmbedding.Feedback.PhysicalBand
