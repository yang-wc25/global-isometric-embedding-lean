import CriticalEmbedding.Feedback.InstalledColumn
import CriticalEmbedding.Feedback.PhysicalMaterialGrades

/-! Keep the gain of every differentiated order on the whole owner
ball, including its first-jet oscillation. The first correction is
read with its full purchased order and the original three auxiliary
prices. The only use of the failed standard class is the numerical
incoming exponent on this very state. -/
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Correction.IntegerCarriers

variable {n stage levels : ℕ} {idx M : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

theorem owner_gradient_variation (G : X → Y) (y : X) (u : Pos)
    (B : ℝ) (hn : 0 ≤ B)
    (smooth : ContDiffOn ℝ ∞ G (ball y (32*(u:ℝ))))
    (paid : ∀ z ∈ ball y (32*(u:ℝ)), (u:ℝ)*‖iteratedFDeriv ℝ 2 G z‖ ≤ B) :
    ∀ z ∈ ball y (32*(u:ℝ)), ‖fderiv ℝ G z - fderiv ℝ G y‖ ≤ 32*B := by
  have up : 0 < (u:ℝ) := u.property
  have regular : ContDiffOn ℝ ∞ (fderiv ℝ G) (ball y (32*(u:ℝ))) :=
    smooth.fderiv_of_isOpen isOpen_ball (by simp)
  have price (z : X) (hz : z ∈ ball y (32*(u:ℝ))) :
      ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ B/(u:ℝ) := by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,le_div_iff₀ up,mul_comm]
    exact paid z hz
  intro z hz
  have bound := (convex_ball y (32*(u:ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (regular.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
    price (mem_ball_self (by positivity)) hz
  calc
    _ ≤ B/(u:ℝ)*‖z-y‖ := bound
    _ ≤ B/(u:ℝ)*(32*(u:ℝ)) := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using (mem_ball.mp hz).le) (div_nonneg hn up.le)
    _ = 32*B := by rw [←mul_assoc,mul_right_comm,div_mul_cancel₀ _ up.ne',mul_comm]

#print axioms owner_gradient_variation

theorem physical_owner_source
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (centers : idx → X) (scale : Pos) (hs : (scale:ℝ) ≤ 1)
    (blocks aux : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (F : M → Y) (sm : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (μ L α ρ : ℝ) (mp : 0 < μ) (unit : μ ≤ 1) (floor : 0 < α)
    (par : PhysicalFeedbackParameters n stage)
    (request : ℕ → Finset (ℕ × ℕ)) (N grid budget : ℕ)
    (paid : selectedMaterialGrade request par N grid (fun _ : Fin levels => grid) 0+1 ≤ budget)
    (p : PhysicalIterationState (n:=n) (M:=M))
    (std : PhysicalIterationStandard atlas centers scale hs blocks g F ((scale:ℝ)*μ) stage p)
    (eps : (blocks stage).ε = blockExponent stage/2048) :
    let charges := fun k => { (blocks k) with
      overlap := (aux k).overlap, partitionPrice := (aux k).partitionPrice,
      transitionPrice := (aux k).transitionPrice }
    let Q := max (blocks (stage+1)).grade (max 1 budget+514)
    let grade := selectedMaterialGrade request par N grid (fun _ : Fin levels => grid)
    PhysicalCorrectionOrderAt atlas centers scale charges g F μ L α ρ stage Q p →
    ∀ (phase : idx → Key → X → ℝ) (tune : idx → Key → ℝ),
    let site := physicalMixedSite atlas win centers scale hs (blocks stage) g F sm μ mp unit stage
      par.β par.beta_pos.le par.fine_width p phase tune
    let h := site.amplitude
    let e := blockExponent stage
    let t := (1+32:ℝ)*h^(e/2-par.β-(e/640-par.β))
    let gain := h^(e/640)
    ∀ u : Pos, (u:ℝ) = t/128 →
      (u:ℝ) = 33*h^(e/2-e/640)/128 ∧
      (u:ℝ) ≤ p.width*h^(blocks stage).ε*gain ∧
      ∀ (i : idx) (y : X), ball y (t/4) ⊆ site.obs i →
        let O := ball y (32*(u:ℝ))
        let G := site.G ∘ ((site.chart i).symm : X → M)
        ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
        (∀ z ∈ O, ∀ w : X, α^2*‖w‖^2 ≤ ‖fderiv ℝ G z w‖^2) ∧
        (∀ j ≤ Q, ∀ z ∈ O,
          (u:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ gain^j*max L 1) ∧
        (∀ z ∈ O, ‖fderiv ℝ G z-fderiv ℝ G y‖ ≤ 32*(gain*max L 1)) ∧
        ∀ l : Fin levels, ∀ j ≤ grade l.castSucc+1, ∀ z ∈ O,
          (u:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ max L 1 := by
  intro charges Q grade source phase tune site h e t gain u width
  let w := p.width*h^(blocks stage).ε
  have hp : 0 < h := site.positive
  have hs' : h ≤ 1 := p.small.le
  have ep : 0 < e := blockExponent_pos _
  have gn : 0 ≤ gain := Real.rpow_nonneg hp.le _
  have gu : gain ≤ 1 := Real.rpow_le_one hp.le hs' (div_nonneg ep.le (by norm_num))
  have scaleEq : w = h^p.incomingExponent*h^(blocks stage).ε := rfl
  have wp : 0 < w := by rw [scaleEq]; positivity
  have exactWidth : (u:ℝ) = 33*h^(e/2-e/640)/128 := by
    rw [width]
    unfold t
    rw [show e/2-par.β-(e/640-par.β) = e/2-e/640 by ring]
    norm_num
  have narrow : (u:ℝ) ≤ w*gain := by
    have inc : p.incomingExponent ≤ e*((64/129:ℝ)*(1+1/4096)) := std.2
    have cost : (blocks stage).ε = e/2048 := eps
    have base : (u:ℝ) ≤ h^(e/2-e/640) := by
      rw [exactWidth]
      linarith only [Real.rpow_nonneg hp.le (e/2-e/640)]
    refine base.trans ?_
    unfold gain
    rw [scaleEq,← Real.rpow_add hp,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hs' (by linarith only [inc,cost,ep])
  refine ⟨exactWidth,narrow,?_⟩
  intro i y sub O G
  have seen : O ⊆ site.obs i := by
    change ball y (32*(u:ℝ)) ⊆ site.obs i
    rw [show 32*(u:ℝ) = t/4 by rw [width]; ring]
    exact sub
  have read := source.carrier_map_prices hs floor i O O Subset.rfl seen w wp.le le_rfl
  change ContDiffOn ℝ ∞ G O ∧ (∀ z ∈ O, Injective (fderiv ℝ G z)) ∧
    (∀ z ∈ O, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ G z v‖^2) ∧
    (∀ j ≤ Q, ∀ z ∈ O, w^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ max L 1) at read
  have rate (j : ℕ) (hj : j ≤ Q) (z : X) (hz : z ∈ O) :
      (u:ℝ)^j*‖iteratedFDeriv ℝ (j+1) G z‖ ≤ gain^j*max L 1 := by
    calc
      _ ≤ (w*gain)^j*‖iteratedFDeriv ℝ (j+1) G z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u.property.le narrow j) (norm_nonneg _)
      _ = gain^j*(w^j*‖iteratedFDeriv ℝ (j+1) G z‖) := by rw [mul_pow,mul_comm (w^j),mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (read.2.2.2 j hj z hz) (pow_nonneg gn _)
  have extra : budget ≤ Q :=
    ((le_max_right 1 budget).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _)
  have one : 1 ≤ Q := (show 1 ≤ grade 0+1 from Nat.succ_pos _).trans (paid.trans extra)
  have nn : 0 ≤ max L 1 := zero_le_one.trans (le_max_right ..)
  refine ⟨read.1,read.2.1,read.2.2.1,rate,
    owner_gradient_variation G y u _ (mul_nonneg gn nn) read.1 ?_,?_⟩
  · intro z hz
    simpa only [pow_one] using rate 1 one z hz
  intro l j hj z hz
  have layers := selected_material_orders request par N grid (fun _ : Fin levels => grid) 0
  have earlier : grade l.castSucc ≤ grade 0 := (layers.2.2.2.2.2 l).2.2.1
  have length : j ≤ Q := (hj.trans (Nat.succ_le_succ earlier)).trans (paid.trans extra)
  exact (rate j length z hz).trans
    (mul_le_of_le_one_left nn (pow_le_one₀ gn gu))

#print axioms physical_owner_source
end CriticalEmbedding.Feedback.PhysicalBand
