import CriticalEmbedding.Feedback.FreshCenterMask
import CriticalEmbedding.Feedback.FourthExitOrders

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {n : ℕ}
local notation "X₀" => CriticalEmbedding.E n

/-- The derivative of the physical partition is priced at the coarse
width, *not* at the larger buffer. Absorb all fixed comparison fees
with half of the width gain and spend two iterations per paid degree.
The cap precedes the amplitude and the actual installation. -/
theorem fresh_center_cap (n r : ℕ) (K : ℝ) (kn : 0 ≤ K) :
    ∃ cap > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) cap,
      let e := blockExponent r
      let w := Real.sqrt (a^e)
      let d := Real.sqrt (a^(e + 2*fourthExitSlope r))
      let gain := (a^e)^(-3:ℝ) * a^(-(e/32))
      let p := nativeGridFeedbackDepth n r - 520 + 1
      let loss := K * (d/w)
      0 < w ∧ 0 < d ∧ 0 ≤ loss ∧ 2*loss ≤ 1 ∧
        gain * loss ^ (2*p) ≤ a ^ (1/8+1/40:ℝ) := by
  let C := 1 + K^2 + 2*K
  have cp : 0 < C := by unfold C; positivity
  have sp := (fourthExitSlope_spec r).1
  refine ⟨min 1 ((C⁻¹) ^ (fourthExitSlope r)⁻¹),lt_min one_pos
    (Real.rpow_pos_of_pos (inv_pos.mpr cp) _),?_⟩
  intro a ha e w d gain p loss
  obtain ⟨ap,small⟩ := ha
  obtain ⟨a₁,ac⟩ := le_min_iff.mp small
  have wp : 0 < w := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have dp : 0 < d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ap _)
  have qp : 0 < d/w := div_pos dp wp
  have ratio : d/w = a^(fourthExitSlope r) := by
    dsimp only [w,d]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ap.le,
      ← Real.rpow_mul ap.le, ← Real.rpow_sub ap]
    congr 1
    ring
  have qc : d/w ≤ C⁻¹ := by
    rw [ratio]
    refine (Real.rpow_le_rpow ap.le ac sp.le).trans_eq ?_
    rw [← Real.rpow_mul (inv_pos.mpr cp).le,inv_mul_cancel₀ sp.ne',Real.rpow_one]
  have pay : C * (d/w) ≤ 1 :=
    (mul_le_mul_of_nonneg_left qc cp.le).trans_eq (mul_inv_cancel₀ cp.ne')
  have bound : 2 * loss ≤ 1 := by
    unfold loss
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (show 2*K ≤ C by unfold C; linarith [sq_nonneg K]) qp.le).trans pay
  have half : loss^2 ≤ d/w := by
    have aux : K^2 * (d/w) ≤ 1 := (mul_le_mul_of_nonneg_right
      (show K^2 ≤ C by unfold C; linarith) qp.le).trans pay
    calc
      loss^2 = K^2 * (d/w) * (d/w) := by unfold loss; ring
      _ ≤ d/w := mul_le_of_le_one_left qp.le aux
  refine ⟨wp,dp,mul_nonneg kn qp.le,bound,?_⟩
  rw [pow_mul]
  have gp : 0 ≤ gain := by unfold gain; positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) half p) gp).trans
    (fourthExitSlope_zero_price n r ap a₁)

section Rows
variable {V L Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Budget on all complete chart readings of one tensor. -/
def freshCenterJet (O : L → Set X₀) (w : ℝ) (j : ℕ) (F : L → X₀ → V) (B : ℝ) : Prop :=
  ∀ i, ∀ x ∈ O i, ∀ k ≤ j, w^k * ‖iteratedFDeriv ℝ k (F i) x‖ ≤ B

private theorem freshCenterJet.cut {O : L → Set X₀} {w : ℝ} {j t : ℕ} {F : L → X₀ → V}
    {B B' : ℝ} (b : freshCenterJet O w j F B) (u : t ≤ j) (v : B ≤ B') :
    freshCenterJet O w t F B' :=
  fun i x hx k hk => (b i x hx k (hk.trans u)).trans v
private theorem freshCenterJet.congr {O : L → Set X₀} {w : ℝ} {j : ℕ} {F G : L → X₀ → V}
    {B : ℝ} (b : freshCenterJet O w j F B)
    (same : ∀ i, ∀ x ∈ O i, G i =ᶠ[𝓝 x] F i) : freshCenterJet O w j G B := by
  intro i x hx k hk
  rw [((same i x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact b i x hx k hk

private theorem freshCenterJet.sub {O : L → Set X₀} {w : ℝ} (wp : 0 < w) {j : ℕ}
    {F G : L → X₀ → V} {B : ℝ} (f : freshCenterJet O w j F B)
    (g : freshCenterJet O w j G B)
    (sF : ∀ i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (F i) x)
    (sG : ∀ i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (G i) x) :
    freshCenterJet O w j (F-G) (2*B) := by
  intro i x hx k hk
  rw [Pi.sub_apply,iteratedFDeriv_sub_apply ((sF i x hx).of_le (by simp))
    ((sG i x hx).of_le (by simp)),two_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg wp.le k)).trans ?_
  rw [mul_add]
  exact add_le_add (f i x hx k hk) (g i x hx k hk)

/-- Use *one* final solution of the ground equation. The update has
the original forcing minus the entire positive-width defect, including
every lower Hermite grade. No sum of separately chosen fields occurs.
The inputs below are one-step bounds on whole tensors and their signed
differences, not solvability of the positive-width equation. -/
theorem fresh_center_picard {w B contraction : ℝ} (wp : 0 < w) (bp : 0 ≤ B) (lp : 0 ≤ contraction)
    (m q : ℕ) (O : L → Set X₀) (seed : Y) (read gap : Y → L → X₀ → V) (renew : Y → Y)
    (reg : ∀ i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (read seed i) x)
    (smooth : ∀ y i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (gap y i) x)
    (step : ∀ y i, ∀ x ∈ O i, read (renew y) i =ᶠ[𝓝 x] (read seed i - gap y i))
    (source : freshCenterJet O w (m+q+1) (read seed) B)
    (face : ∀ k ≤ m+q, ∀ y, freshCenterJet O w (k+1) (read y) (2*B) →
      freshCenterJet O w k (gap y) B)
    (lip : ∀ k ≤ m+q, ∀ y z, freshCenterJet O w (k+1) (read y) (2*B) →
      freshCenterJet O w (k+1) (read z) (2*B) →
      ∀ c ≥ (0 : ℝ), freshCenterJet O w (k+1) (read y - read z) c →
        freshCenterJet O w k (gap y - gap z) (contraction*c)) :
    let y := renew^[q] seed
    freshCenterJet O w (m+1) (read y) (2*B) ∧
      freshCenterJet O w m (read seed - read y - gap y) (B*contraction^q) := by
  let f (j : ℕ) := renew^[j] seed
  have nextStep (j : ℕ) : f (j+1) = renew (f j) := Function.iterate_succ_apply' _ _ _
  have inv (j : ℕ) (jt : j ≤ q) :
      freshCenterJet O w (m+(q-j)+1) (read (f j)) (2*B) ∧
      freshCenterJet O w (m+(q-j)) (read (f (j+1)) - read (f j)) (B*contraction^j) := by
    induction j with
    | zero =>
      simp only [Nat.sub_zero,pow_zero,mul_one]
      have start : freshCenterJet O w (m+q+1) (read (f 0)) (2*B) :=
        source.cut le_rfl (by linarith)
      refine ⟨start,?_⟩
      have base := face (m+q) le_rfl (f 0) start
      intro i x hx k hk
      have eq : (read (f 1) - read (f 0)) i =ᶠ[𝓝 x] -(gap (f 0) i) := by
        rw [Pi.sub_apply,show f 1 = renew (f 0) from nextStep 0]
        filter_upwards [step (f 0) i x hx] with u hu
        simp only [Pi.sub_apply,Pi.neg_apply] at hu ⊢
        rw [hu,show f 0 = seed from rfl]
        abel
      rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_neg_apply,norm_neg]
      exact base i x hx k hk
    | succ j ih =>
      obtain ⟨cur,last⟩ := ih (by omega)
      let t := m+(q-(j+1))
      have de : m + (q-j) = t+1 := by unfold t; omega
      rw [de] at cur last
      have nxt : freshCenterJet O w (t+1) (read (f (j+1))) (2*B) := by
        have hit := face (t+1) (by omega) (f j) cur
        rw [nextStep]
        exact ((source.cut (show t+1 ≤ m+q+1 by omega) le_rfl).sub wp hit reg
          (smooth (f j))).congr (step (f j))
      refine ⟨nxt,?_⟩
      have move := lip t (by omega) (f (j+1)) (f j) nxt
        (cur.cut (Nat.le_succ _) le_rfl) _ (mul_nonneg bp (pow_nonneg lp _)) last
      rw [show B*contraction^(j+1) = contraction*(B*contraction^j) by ring]
      intro i x hx k hk
      have eq : (read (f (j+1+1)) - read (f (j+1))) i =ᶠ[𝓝 x]
          -((gap (f (j+1)) - gap (f j)) i) := by
        rw [Pi.sub_apply,nextStep (j+1)]
        filter_upwards [step (f (j+1)) i x hx,step (f j) i x hx] with u hu hv
        simp only [Pi.sub_apply,Pi.neg_apply] at hu hv ⊢
        rw [hu,show read (f (j+1)) i u = read seed i u - gap (f j) i u by rw [nextStep j]; exact hv]
        abel
      rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_neg_apply,norm_neg]
      exact move i x hx k hk
  obtain ⟨fee,paid⟩ := inv q le_rfl
  simp only [Nat.sub_self,add_zero] at fee paid
  refine ⟨fee,paid.congr ?_⟩
  intro i x hx
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,nextStep q]
  filter_upwards [step (f q) i x hx] with u hu
  simp only [Pi.sub_apply] at hu ⊢
  rw [hu]
  change read seed i u - read (f q) i u - gap (f q) i u = _
  abel

end Rows

section Charge
variable {I L V Y W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Θ : I → Type*} [∀ i, MeasurableSpace (Θ i)]
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)

/-- A single payment on the same centres, lifted angular law and
physical slots. The buffer only enters the Hermite argument d/b,
whereas every spatial derivative and the contraction use d/w. The
linear observer assembly may include transport to overlapping charts.
The coefficient K is fixed before the amplitude; its one-step
bounds below must hold on the entire funded ball, not just a single orbit. -/
theorem fresh_center_iteration (r m : ℕ) (K : ℝ) (kn : 0 ≤ K) :
    ∃ cap > (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) cap,
    let e := blockExponent r
    let w := Real.sqrt (a^e)
    let d := Real.sqrt (a^(e + 2*fourthExitSlope r))
    let gain := (a^e)^(-3:ℝ) * a^(-(e/32))
    let p := nativeGridFeedbackDepth n r - 520 + 1
    ∀ (B b : ℝ), 0 ≤ B → w ≤ b → b ≤ 1 →
    ∀ (O : L → Set X₀) (seed : Y) (choose : Y → W) (renew : Y → Y)
      (read : Y → L → X₀ → V) (strain ground : W → L → X₀ → V)
      (ν : ∀ i, Measure (Θ i)) (point : ∀ i, Θ i → Z) (lift : I → X₀ →L[ℝ] Z)
      (energy : W → I → Jₜ → ℝ)
      (assemble : (I → X₀ → ℝ) → L → X₀ → V) (usable : W → Prop),
    let bill := gain * B
    let price := freshCenterJet O w
    let defect := fun c : W => assemble fun i x =>
      ∫ t : X₀ × Θ i,
        (freshCenterRow (energy c i) (lift i) (point i) (d/b) d t x -
          freshCenterRow (energy c i) (lift i) (point i) 0 0 t x)
        ∂(volume : Measure X₀).prod (ν i)
    let gap := fun y => defect (choose y)
    let J := m+2*p
    (∀ i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (read seed i) x) →
    (∀ y i, ∀ x ∈ O i, ContDiffAt ℝ ∞ (gap y i) x) →
    (∀ y i, ∀ x ∈ O i, read (renew y) i =ᶠ[𝓝 x] (read seed i - gap y i)) →
    (∀ y i, ∀ x ∈ O i, read y i =ᶠ[𝓝 x] (strain (choose y) i + ground (choose y) i)) →
    (∀ y, price (m+1) (read y) (2*bill) → usable (choose y)) →
    price (J+1) (read seed) bill →
    (∀ k ≤ J, ∀ y, price (k+1) (read y) (2*bill) →
      price k (gap y) (K*(d/w)*(2*bill))) →
    (∀ k ≤ J, ∀ y z, price (k+1) (read y) (2*bill) → price (k+1) (read z) (2*bill) →
      ∀ c ≥ 0, price (k+1) (read y - read z) c →
        price k (gap y - gap z) (K*(d/w)*c)) →
    let y := renew^[2*p] seed
    let field := choose y
    usable field ∧ price (m+1) (read y) (2*bill) ∧
      price m (read seed - strain field - (ground field + defect field))
        (a^(1/8+1/40:ℝ) * B) := by
  obtain ⟨cap,cp,spend⟩ := fresh_center_cap n r K kn
  refine ⟨cap,cp,?_⟩
  intro a ha e w d gain p B b bn _ _ O seed choose renew read strain ground ν point lift energy
    assemble usable bill price defect gap J reg smooth step base legal source direct lip y field
  obtain ⟨wp,_,lp,half,final⟩ := spend a ha
  have ap := ha.1
  have paid : 0 ≤ bill := by unfold bill gain; positivity
  have face (k) (hk : k ≤ J) (u) (hu : price (k+1) (read u) (2*bill)) :
      price k (gap u) bill := by
    apply (direct k hk u hu).cut le_rfl
    change K*(d/w)*(2*bill) ≤ bill
    rw [←mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_of_le_one_left paid half
  obtain ⟨chosen,err⟩ := fresh_center_picard wp paid lp m (2*p) O seed read gap renew
    reg smooth step source face lip
  refine ⟨legal y chosen,chosen,(err.cut le_rfl ?_).congr ?_⟩
  · change gain * B * (K*(d/w))^(2*p) ≤ _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right final bn
  intro i x hx
  filter_upwards [base y i x hx] with u hu
  change read seed i u - strain (choose y) i u - (ground (choose y) i u + gap y i u) =
    read seed i u - read y i u - gap y i u
  rw [hu,Pi.add_apply]
  abel

end Charge
#print axioms fresh_center_cap
#print axioms fresh_center_picard
#print axioms fresh_center_iteration
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
