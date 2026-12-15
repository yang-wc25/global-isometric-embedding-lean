import CriticalEmbedding.Feedback.FreshBandOwner
import CriticalEmbedding.Feedback.FineValues
import CriticalEmbedding.Feedback.BandSchedule

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)


/-- The observed velocity costs one additional real derivative.  It
already fits both the physical geometry purchase and every retained
Hermite profile order, including the final predecessor. -/
theorem broad_band_orders (m L depth : ℕ) (need : ℕ → ℕ) (t : Fin depth) :
    let N := quarticFeedbackBase m L ((0:Fin 2).castSucc)
    let grade := historyGrade depth N need
    quarticFeedbackOrder m L + 1 ≤ 8*(grade t.succ+1)+1 ∧
    quarticFeedbackOrder m L + 2 ≤ grade 0 := by
  intro N grade
  have lower (a : ℕ) : N ≤ historyBackward N need a := by
    cases a with
    | zero => rfl
    | succ a =>
      rw [historyBackward]
      exact (Nat.le_add_right N 3).trans (le_max_left _ _)
  have lt : N ≤ grade t.succ := lower _
  have ref : quarticFeedbackOrder m L+1 ≤ 8*(N+1)+1 := by
    simp only [N,quarticFeedbackBase,quarticFeedbackOrder,Fin.val_castSucc,Fin.val_zero]
    omega
  have row := (history_grade depth N need).2 t
  have jump : 8*(grade t.succ+1)+1+1 ≤ grade 0 := row.2.2.1.trans row.2.2.2
  omega

/-- Every actual inter-band clock is at least the installed final
wavelength; this is not a comparison with a fourth-order exit width. -/
theorem broad_band_wavelength (par : PhysicalFeedbackParameters n stage)
    (t : Fin depth) {h : ℝ} (hp : 0 < h) (unit : h ≤ 1) :
    h^(blockExponent stage+2*par.β) ≤ (bandWidth par depth h t.succ.val)^2 := by
  have dp : 0 < (depth:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt t.isLt
  have le : (t.succ.val:ℝ) ≤ depth := by exact_mod_cast Nat.succ_le_of_lt t.isLt
  rw [bandWidth,Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
  apply Real.rpow_le_rpow_of_exponent_ge hp unit
  apply add_le_add le_rfl
  unfold stepExponent
  calc
    _ ≤ 2*(par.β/depth)*(depth:ℝ) :=
      mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (div_nonneg par.beta_pos.le dp.le))
    _ = _ := by field_simp

/-- Read all the actual Hermite visits at a single selected node.
Here the layer's position already contains its atom multiplier but not
the final geometric depth multiplier. -/
theorem broad_visit_motion {ℓ : ℕ} (par : PhysicalFeedbackParameters n stage)
    (fee solution : Fin (ℓ+1) → ℝ)
    (nf : ∀ i, 0 ≤ fee i) (ns : ∀ i, 0 ≤ solution i)
    (initial P freq : ℝ) (start : 0 ≤ initial) (np : 0 ≤ P)
    (site : Site₀) (i : idx) (layer : PhysicalBand n M) (pt : Fin layer.count)
    (g : ℕ) (d₀ : Pos₀) (small : (d₀:ℝ) ≤ 1) (thin : site.δ ≤ (d₀:ℝ)^2)
    {O : Set X₀} (op : IsOpen O) (c : X₀) (ξ : StrongDual ℝ X₀) (hf : ‖ξ‖ ≤ freq)
    (mass : ℝ) (body : Set M)
    (win : body ⊆ site.window i)
    (whereAt : ∀ p ∈ body,site.chart i p ∈ O)
    (rr : tsupport (layer.primary.realPosition pt) ⊆ body)
    (ii : tsupport (layer.primary.imagPosition pt) ⊆ body)
    (U V : Unit → ℕ → M → Y₀)
    (realEq : layer.primary.realPosition pt =
      Real.sqrt mass • ∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, U j p)
    (imagEq : layer.primary.imagPosition pt =
      Real.sqrt mass • ∑ p ∈ Finset.range (ℓ+1), (1:ℝ) • ∑ j, V j p) :
    let gain := 7*(blockExponent stage/5120)
    let unit := registeredFineValues fee 1 par.η gain initial
    let base := ∑ p, solution p*unit p.val
    let e := site.chart i
    let h := site.amplitude
    let vals := registeredFineValues fee h par.η gain initial
    let φ := fun _ : Unit => fun x => ξ (x-c)
    let wave := fun _ : Unit => (d₀:ℝ)^2
    let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ)) φ wave
    (∀ p : Fin (ℓ+1),
      let price := P*(d₀:ℝ)^2*(solution p*h^(-par.η)*vals p.val)
      ∃ re im : X₀ → Y₀,
        ForcingJet (g+1) d₀ O O re price ∧ ForcingJet (g+1) d₀ O O im price ∧
        ∀ x ∈ O,
          U () p.val (e.symm x) = (carrier x).re • re x + (-(carrier x).im) • im x ∧
          V () p.val (e.symm x) = (carrier x).im • re x + (carrier x).re • im x) →
    let cost := packetTransitionPrice (site.transition (g-2)) g *
      (broadHarmonicCost (g+1) freq * (P*base))
    ∀ b z, z ∈ site.obs b →
      let value := if (site.chart b).symm z ∈ body then Real.sqrt mass * (cost*h^(-par.η)) else 0
      NativePacketBound (site.chart b) z g site.δ (layer.primary.realPosition pt) value ∧
      NativePacketBound (site.chart b) z g site.δ (layer.primary.imagPosition pt) value := by
  intro gain unit base e h vals φ wave carrier prices cost
  let bill := fun p => solution p*h^(-par.η)*vals p.val
  obtain ⟨_,re,im,left,right,rotate⟩ :=
    registered_fine_slow_sum (J:=g+1) e (U ()) (V ()) d₀ carrier bill P op prices
  obtain ⟨_,_,total⟩ := registered_fine_values_sharp par fee solution nf ns h initial
    site.positive site.small start
  have higher : (d₀:ℝ)^2*(P*∑ p,bill p) ≤ (d₀:ℝ)^2*(P*(base*h^(-par.η))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left total np) (sq_nonneg _)
  have jets := broad_observed_pair site i layer pt g d₀ small thin op c ξ hf
    re im (left.increase higher) (right.increase higher) mass body win whereAt rr ii
    (fun x hx => by
      obtain ⟨u,v⟩ := rotate x hx
      rw [realEq,imagEq]
      simp only [one_smul,Fintype.sum_unique,Pi.smul_apply]
      exact ⟨congrArg (fun y => Real.sqrt mass • y) u,congrArg (fun y => Real.sqrt mass • y) v⟩)
  have eq : packetTransitionPrice (site.transition (g-2)) g *
      (Real.sqrt mass * (broadHarmonicCost (g+1) freq * (P*(base*h^(-par.η))))) =
      Real.sqrt mass * (cost*h^(-par.η)) := by dsimp only [cost]; ring
  dsimp only at jets
  rw [eq] at jets
  exact jets

/-- Use a common cutoff for all positions of the retained layer. The
angular and radial losses together use less than half of the movement
reserve. The cutoff uses no sampled rows or installation. -/
theorem broad_movement_cutoff (par : PhysicalFeedbackParameters n stage)
    (A : ℝ) (nn : 0 ≤ A) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cap →
      |Real.sqrt h| *(A*h^(-(2*(n:ℝ)*par.β+par.η))) ≤ h^(1/2-1/40:ℝ)/2 := by
  let B := 1+2*A
  have bp : 0 < B := by unfold B; positivity
  refine ⟨B^(-80:ℝ),Real.rpow_pos_of_pos bp _,?_⟩
  intro h hp one tiny
  have margin : 2*(n:ℝ)*par.β+par.η ≤ 1/80 := by
    have e := par.determinant_loss
    unfold physicalFeedbackMargin at e
    linarith only [e,blockExponent_le stage]
  have limit : 2*A*h^(1/80:ℝ) ≤ 1 := by
    have small := Real.rpow_le_rpow hp.le tiny (show (0:ℝ)≤1/80 by norm_num)
    rw [←Real.rpow_mul bp.le,show (-80:ℝ)*(1/80) = -1 by norm_num,Real.rpow_neg_one] at small
    exact (mul_le_mul (show 2*A ≤ B by unfold B; linarith) small
      (Real.rpow_nonneg hp.le _) bp.le).trans_eq (mul_inv_cancel₀ bp.ne')
  rw [abs_of_nonneg (Real.sqrt_nonneg h),Real.sqrt_eq_rpow]
  have cmp := Real.rpow_le_rpow_of_exponent_ge hp one
    (show (1/2-1/40:ℝ)+1/80 ≤ 1/2+ -(2*(n:ℝ)*par.β+par.η) by linarith only [margin])
  calc
    _ = A*h^((1/2:ℝ)+ -(2*(n:ℝ)*par.β+par.η)) := by rw [Real.rpow_add hp];ring
    _ ≤ A*h^((1/2-1/40:ℝ)+1/80) := mul_le_mul_of_nonneg_left cmp nn
    _ = h^(1/2-1/40:ℝ)/2*(2*A*h^(1/80:ℝ)) := by rw [Real.rpow_add hp];ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) limit

/-- The blank slot outside the true support has zero cost. The
counted part uses the actual mass only once, via its square root. -/
theorem broad_measured_motion (par : PhysicalFeedbackParameters n stage)
    (region fee B : ℝ) (rn : 0 ≤ region) (fnn : 0 ≤ fee) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ cap →
    ∀ (L : ℕ) (live : Fin L → Prop) [DecidablePred live]
      (mass speed : Fin L → ℝ),
    ((Finset.univ.filter live).card:ℝ) ≤ region*h^(-(2*(n:ℝ)*par.β)) →
    (∀ i, live i → mass i ≤ (h^par.β)^n*B) →
    (∀ i, live i → speed i ≤ fee*h^(-par.η)) →
    |Real.sqrt h| *(∑ i, if live i then Real.sqrt (mass i)*speed i else 0) ≤
      h^(1/2-1/40:ℝ)/2 := by
  obtain ⟨C,cp,cap⟩ := broad_movement_cutoff par (region*(Real.sqrt B*fee)) (by positivity)
  refine ⟨C,cp,?_⟩
  intro h hp small thin L live dec mass speed many rows velocities
  apply le_trans _ (cap h hp small thin)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [←Finset.sum_filter]
  have sqrtCap (i) (hi : live i) : Real.sqrt (mass i) ≤ Real.sqrt B := by
    by_cases bn : 0 ≤ B
    · exact Real.sqrt_le_sqrt ((rows i hi).trans
        (mul_le_of_le_one_left bn (pow_le_one₀ (Real.rpow_nonneg hp.le _)
          (Real.rpow_le_one hp.le small par.beta_pos.le))))
    have less := (rows i hi).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge bn))
    rw [Real.sqrt_eq_zero_of_nonpos less]
    exact Real.sqrt_nonneg _
  calc
    _ ≤ ∑ _i ∈ Finset.univ.filter live, Real.sqrt B*(fee*h^(-par.η)) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have good := (Finset.mem_filter.mp hi).2
      exact (mul_le_mul_of_nonneg_left (velocities i good) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (sqrtCap i good) (by positivity))
    _ ≤ region*h^(-(2*(n:ℝ)*par.β))*(Real.sqrt B*(fee*h^(-par.η))) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right many (by positivity)
    _ = _ := by rw [show -(2*(n:ℝ)*par.β+par.η) = -(2*(n:ℝ)*par.β)+ -par.η by ring,Real.rpow_add hp];ring

#print axioms broad_band_orders
#print axioms broad_visit_motion
#print axioms broad_band_wavelength
#print axioms broad_movement_cutoff
#print axioms broad_measured_motion
end CriticalEmbedding.Feedback.PhysicalBand
