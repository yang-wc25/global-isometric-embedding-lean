import CriticalEmbedding.Feedback.PurchasedCubicOrders
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Endpoint.MeanModeAssembly

/-!
# Two observing orders for the signed mean

The derivative allowance for a signed term decreases by its actual
index. Cut at the number of moments bought by the first depth plus
one visits. The retained derivatives and the discarded powers then
fit the two different orders of the same physical mean.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Convergence
open scoped BigOperators Classical NNReal

variable {n stage : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Slots" => (ℕ → ℕ → Finset (ℕ × ℕ))

private theorem purchased_mean_extra (grid : Slots) (N J k p : ℕ) :
    let g := registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N J
    g k + p*N ≤ g (k+p) := by
  intro g
  induction p with
  | zero => simp
  | succ p ih =>
    have inc : g (k+p) + N ≤ g (k+p+1) := by
      have step := ((registered_primary_orders grid (registeredPrimarySectionSlots grid)
        N J (k+p+1)).2.2 0 (Nat.succ_pos _)).2.2.1
      simpa only [Nat.sub_zero,Nat.add_sub_cancel,g] using step
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (Nat.add_le_add_right ih N).trans inc

/-- The high derivative allowance is paid with the same rectangular
requests as the primary visits. The low allowance uses the original
signed series through its last actual term. -/
theorem purchased_mean_orders (grid : Slots) (m N depth q base : ℕ)
    (large : 20 ≤ depth) (moments : 7 ≤ N)
    (low : quarticFeedbackBase m depth 0 ≤ base) :
    let t := depth/2+1
    let g := registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) N
    let J := quarticFeedbackBase m depth 0 + 3
    let high := g (quarticFeedbackBase m depth 1+3) (t+1+1)
    let need := g J (2*depth+1+1+1)
    let cut := (depth+1)*N
    need+1 ≤ q →
    high+depth+6+cut ≤ need ∧
      ∀ j : Fin (q+1),
        (j.val < cut → high+depth+5 ≤ base+q+5-j.val) ∧
        quarticFeedbackBase m depth 0+3 ≤ base+q+5-j.val := by
  intro t g J high need cut fit
  have start : high+depth+6 ≤ g J (depth+2) := by
    have room := ((purchased_cubic_prefix_orders grid m N depth large moments).1 depth le_rfl).1
    change high+depth+6 ≤ g J (2*depth+1+1-depth) at room
    rwa [show 2*depth+1+1-depth = depth+2 by omega] at room
  have span : g J (depth+2) + cut ≤ need := by
    have room := purchased_mean_extra grid N J (depth+2) (depth+1)
    change g J (depth+2) + cut ≤ g J (depth+2+(depth+1)) at room
    rwa [show depth+2+(depth+1) = 2*depth+1+1+1 by omega] at room
  have total := (Nat.add_le_add_right start cut).trans span
  refine ⟨total,?_⟩
  intro j
  have hj := j.isLt
  omega

/-- Retain the ratio in the signed source price. The power of the
fine width is divided by the power of the original broad width
before summing the bills. -/
theorem RegisteredHermiteBudget.purchased_mean_power
    {ids : Slots} {J dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n stage} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J (2*nativeGridFeedbackDepth n stage+1)
      par dim power a material degree)
    {N : ℕ} (moment : 7*(blockExponent stage/5120) < (N:ℝ)*par.β)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (j : ℕ) :
    let depth := nativeGridFeedbackDepth n stage
    let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim)
      (fun _ => power)) : ℝ)
    let γ := 5/3+4*C*(par.β+par.η)
    let d := Real.sqrt (h^(blockExponent stage+2*par.β))
    let v := Real.sqrt (h^blockExponent stage)
    let price := d^2*d^j/v^j
    0 ≤ price ∧ price ≤ 1 ∧ ((depth+1)*N ≤ j → price ≤ h^γ) := by
  intro depth C γ d v price
  have fine : d = v*h^par.β := by
    dsimp only [d,v]
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,
      ← Real.rpow_mul hp.le,← Real.rpow_add hp]
    congr 1
    ring
  have pos : 0 < v := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have eq : price = d^2*h^((j:ℝ)*par.β) := by
    unfold price
    rw [mul_div_assoc,← div_pow,fine,mul_div_cancel_left₀ _ pos.ne',
      ← Real.rpow_mul_natCast hp.le,mul_comm par.β]
  have bound : d^2 ≤ 1 := by
    unfold d
    rw [Real.sq_sqrt (Real.rpow_nonneg hp.le _)]
    exact Real.rpow_le_one hp.le small
      (add_nonneg (blockExponent_pos stage).le (mul_nonneg (by norm_num) par.beta_pos.le))
  have cap : price ≤ h^((j:ℝ)*par.β) := by
    rw [eq]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) bound
  refine ⟨by rw [eq]; exact mul_nonneg (sq_nonneg d) (Real.rpow_nonneg hp.le _),
    cap.trans (Real.rpow_le_one hp.le small (mul_nonneg (Nat.cast_nonneg _) par.beta_pos.le)),?_⟩
  intro late
  have rate := (paid.purchased_cubic_margins.2.2 ⟨depth+1,by omega⟩
    (show depth < depth+1 by omega)).2
  change 5/3 < ((depth+1:ℕ):ℝ)*(7*(blockExponent stage/5120)) -
    ((depth+1+1:ℕ):ℝ)*par.η - 4*C*(par.β+par.η) at rate
  have wide : ((depth+1:ℕ):ℝ)*(N:ℝ) ≤ (j:ℝ) := by exact_mod_cast late
  apply cap.trans
  apply Real.rpow_le_rpow_of_exponent_ge hp small
  unfold γ
  linarith only [rate,mul_le_mul_of_nonneg_left moment.le (Nat.cast_nonneg (α:=ℝ) (depth+1)),
    mul_le_mul_of_nonneg_right wide par.beta_pos.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (depth+1+1)) par.eta_pos.le]

#print axioms purchased_mean_orders
#print axioms RegisteredHermiteBudget.purchased_mean_power

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Convergence

open Smoothing Endpoint Installation Installation.FirstJetClass Installation.PolarGap Correction.Phase1
open Installation.NativeAccelerationJets

variable {n q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Op" => X →L[ℝ] Y
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

/-- Retain the outer quadratic factor in every signed position.
The index of a term is the one in the original finite sum. -/
def purchasedSignedColumn (d : ℝ) (Q : Fin (q+1) → QuarticMeanField n M)
    (j : Fin (q+1)) : QuarticMeanField n M :=
  ⟨(d^2*d^j.val) • (Q j).field,(Q j).smooth.const_smul _⟩

def purchasedMeanVelocity (e : OpenPartialHomeomorph M X) (P : QuarticMeanField n M)
    (z : X) : Op × Op :=
  (fderiv ℝ (P.field ∘ (e.symm : X → M)) z,0)

private theorem purchased_mean_sum_jet (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (Z : Set X) (inside : Z ⊆ e.target)
    (v : Pos) (N : ℕ) {I : Type*} (s : Finset I) (Q : I → QuarticMeanField n M)
    (cost : I → ℝ) (nn : ∀ j ∈ s, 0 ≤ cost j)
    (jets : ∀ j ∈ s, ∀ k ≤ N, ∀ z ∈ Z,
      (v:ℝ)^k*‖iteratedFDeriv ℝ (k+1) ((Q j).field ∘ (e.symm : X → M)) z‖ ≤ cost j) :
    ForcingJet N v e.target Z (fderiv ℝ ((finiteNormalMean s Q).field ∘
      (e.symm : X → M))) (∑ j ∈ s, cost j) := by
  have smooth : ContDiffOn ℝ ∞ ((finiteNormalMean s Q).field ∘ (e.symm : X → M)) e.target :=
    ((finiteNormalMean s Q).smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  refine ForcingJet.derivative e.open_target smooth (Finset.sum_nonneg nn) ?_
  intro k hk z hz
  let f := fun i => (Q i).field ∘ (e.symm : X → M)
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas he (inside hz)
  have reg (i : I) (_ : i ∈ s) : ContDiffAt ℝ (k+1 : ℕ) (f i) z :=
    (((Q i).smooth.contMDiffAt.comp z inverse).contDiffAt).of_le (by simp)
  have same : (finiteNormalMean s Q).field ∘ (e.symm : X → M) = ∑ i ∈ s, f i := by
    funext x
    simp [finiteNormalMean,f,Function.comp_def,Finset.sum_apply]
  rw [same,iteratedFDeriv_sum_apply reg]
  calc
    _ ≤ (v:ℝ)^k * ∑ i ∈ s, ‖iteratedFDeriv ℝ (k+1) (f i) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _ = ∑ i ∈ s, (v:ℝ)^k * ‖iteratedFDeriv ℝ (k+1) (f i) z‖ := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => jets i hi k hk z hz

private theorem purchased_mean_chart_add {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (P Q : QuarticMeanField n M) (same : W.mean = P.field + Q.field)
    (z : X) (hz : z ∈ e.target) :
    fullIntegerVelocityOperators tab e z none =
      purchasedMeanVelocity e P z + purchasedMeanVelocity e Q z := by
  have nil : (actualVelocity (I:=IM) (0 : M → Y) (e.symm z)).comp (inverseChartTangent e z) = 0 := by
    ext u c
    have eq := fderiv_chart_repr_apply (0 : M → Y) e he hz
      (mdifferentiableAt_const : MDifferentiableAt IM 𝓘(ℝ,Y) (0 : M → Y) (e.symm z)) u
    change fderiv ℝ (fun _ : X => (0:Y)) z u = _ at eq
    rw [fderiv_const_apply] at eq
    exact congrArg (fun v : Y => v c) eq.symm
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas he hz
  have add : fderiv ℝ (W.mean ∘ (e.symm : X → M)) z =
      fderiv ℝ (P.field ∘ (e.symm : X → M)) z + fderiv ℝ (Q.field ∘ (e.symm : X → M)) z := by
    rw [same]
    exact fderiv_add
      ((P.smooth.contMDiffAt.comp z inverse).contDiffAt.differentiableAt (by simp))
      ((Q.smooth.contMDiffAt.comp z inverse).contDiffAt.differentiableAt (by simp))
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro u
    have eq := fderiv_chart_repr_apply W.mean e he hz
      (W.meanSmooth.contMDiffAt.mdifferentiableAt (by simp)) u
    rw [add] at eq
    simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
      inv_one,Complex.one_re,Complex.one_im,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      one_smul,zero_smul,neg_zero,sub_zero,purchasedMeanVelocity,Prod.fst_add]
    exact eq.symm
  · apply ContinuousLinearMap.ext
    intro u
    simp only [fullIntegerVelocityOperators,weightPhaseSlot,weightRealSlot,weightImagSlot,
      inv_one,Complex.one_re,Complex.one_im,nil,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply,zero_smul,one_smul,neg_zero,smul_zero,sub_zero,purchasedMeanVelocity,
      Prod.snd_add,add_zero]

/-- The triangular mean is retained in full. Both bands use exactly the
signed terms of the original receipt, including the last index. -/
def purchasedMeanBands (P : QuarticMeanField n M) (d : ℝ)
    (Q : Fin (q+1) → QuarticMeanField n M) (cut : ℕ) :
    QuarticMeanField n M × QuarticMeanField n M :=
  let first := finiteNormalMean (Finset.univ.filter (fun j : Fin (q+1) => j.val < cut))
    (purchasedSignedColumn d Q)
  let last := finiteNormalMean (Finset.univ.filter (fun j : Fin (q+1) => ¬ j.val < cut))
    (purchasedSignedColumn d Q)
  (⟨P.field+first.field,P.smooth.add first.smooth⟩,last)

theorem purchased_mean_bands_exact (P : QuarticMeanField n M) (d : ℝ)
    (Q : Fin (q+1) → QuarticMeanField n M) (cut : ℕ) :
    let band := purchasedMeanBands P d Q cut
    P.field + d^2 • (∑ j : Fin (q+1), d^j.val • (Q j).field) = band.1.field + band.2.field := by
  intro band
  let f := fun j : Fin (q+1) => (purchasedSignedColumn d Q j).field
  have scaled : d^2 • (∑ j : Fin (q+1), d^j.val • (Q j).field) = ∑ j, f j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_smul (d^2) (d^j.val) (Q j).field
  rw [scaled,← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (q+1) => j.val < cut) f,← add_assoc] <;> rfl

/-- Read both mean velocities on the very chart used for all other
columns. The two independent sums of prices use the original signs
and carry no loss from counting an inactive grid of primary modes. -/
theorem purchased_mean_clocks {W : QuarticWeight n M} (tab : WeightCarrierTable W)
    (P : QuarticMeanField n M) (d : ℝ) (Q : Fin (q+1) → QuarticMeanField n M) (cut : ℕ)
    (same : W.mean = P.field + d^2 • (∑ j : Fin (q+1), d^j.val • (Q j).field))
    (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M)
    (Z : Set X) (inside : Z ⊆ e.target) (v : Pos) (high low : ℕ)
    (head : ℝ) (cost : Fin (q+1) → ℝ) (hn : 0 ≤ head) (nn : ∀ j, 0 ≤ cost j)
    (triangle : ∀ k ≤ high, ∀ z ∈ Z, (v:ℝ)^k*‖iteratedFDeriv ℝ (k+1)
      (P.field ∘ (e.symm : X → M)) z‖ ≤ head)
    (signed : ∀ j : Fin (q+1), ∀ k ≤ (if j.val < cut then high else low), ∀ z ∈ Z,
      (v:ℝ)^k*‖iteratedFDeriv ℝ (k+1)
        ((purchasedSignedColumn d Q j).field ∘ (e.symm : X → M)) z‖ ≤ cost j) :
    let I := Finset.univ.filter (fun j : Fin (q+1) => j.val < cut)
    let J := Finset.univ.filter (fun j : Fin (q+1) => ¬ j.val < cut)
    let band := purchasedMeanBands P d Q cut
    let first := purchasedMeanVelocity e band.1
    let last := purchasedMeanVelocity e band.2
    let early := head + ∑ j ∈ I, cost j
    let late := ∑ j ∈ J, cost j
    (∀ z ∈ e.target, fullIntegerVelocityOperators tab e z none = first z + last z) ∧
    ForcingJet high v e.target Z (fun z => (first z).1) early ∧
    ForcingJet high v e.target Z (fun z => (first z).2) early ∧
    ForcingJet low v e.target Z (fun z => (last z).1) late ∧
    ForcingJet low v e.target Z (fun z => (last z).2) late := by
  intro I J band first last early late
  have identity : W.mean = band.1.field + band.2.field :=
    same.trans (purchased_mean_bands_exact P d Q cut)
  have hp : 0 ≤ early := add_nonneg hn (Finset.sum_nonneg fun j _ => nn j)
  have lp : 0 ≤ late := Finset.sum_nonneg fun j _ => nn j
  let terms := purchasedSignedColumn d Q
  have before := purchased_mean_sum_jet e he Z inside v high I terms cost (fun j _ => nn j)
    (fun j hj k hk => signed j k (by rw [if_pos (Finset.mem_filter.mp hj).2]; exact hk))
  have after := purchased_mean_sum_jet e he Z inside v low J terms cost (fun j _ => nn j)
    (fun j hj k hk => signed j k (by rw [if_neg (Finset.mem_filter.mp hj).2]; exact hk))
  refine ⟨purchased_mean_chart_add tab e he band.1 band.2 identity,?_,
    (ForcingJet.zero (V:=Op) (N:=high) (ell:=v) (U:=e.target) (Z:=Z)).increase hp,
    after,(ForcingJet.zero (V:=Op) (N:=low) (ell:=v) (U:=e.target) (Z:=Z)).increase lp⟩
  have smooth : ContDiffOn ℝ ∞ (P.field ∘ (e.symm : X → M)) e.target :=
    (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have lead := ForcingJet.derivative e.open_target smooth hn triangle
  refine ForcingJet.congr e.open_target inside (ForcingJet.add e.open_target inside lead before) ?_
  intro z hz
  have inverse := contMDiffAt_symm_of_mem_maximalAtlas he hz
  exact fderiv_add
    ((P.smooth.contMDiffAt.comp z inverse).contDiffAt.differentiableAt (by simp))
    (((finiteNormalMean I terms).smooth.contMDiffAt.comp z inverse).contDiffAt.differentiableAt (by simp))

#print axioms purchasedSignedColumn
#print axioms purchasedMeanVelocity
#print axioms purchasedMeanBands
#print axioms purchased_mean_bands_exact
#print axioms purchased_mean_clocks

end CriticalEmbedding.Convergence
end
