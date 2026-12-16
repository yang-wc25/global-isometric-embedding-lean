import CriticalEmbedding.Feedback.PhysicalHistoryReserve
import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! A common width allowance for the original finite band schedule.

The number of bands and all numerical tail fees are fixed in advance.
This construction never takes a minimum over the later physical rooms
or lattice points, whose number could depend on the failed state.
-/

noncomputable section
open Set
open scoped BigOperators
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Feedback Convergence Convergence.Smoothing

def commonHistoryRatio {I : Type*} [Fintype I] (ratio : I → ℝ) : ℝ :=
  1 / (1 + ∑ i, 1 / ratio i)

theorem common_history_ratio {I : Type*} [Fintype I] (ratio : I → ℝ)
    (positive : ∀ i, 0 < ratio i) :
    0 < commonHistoryRatio ratio ∧ commonHistoryRatio ratio ≤ 1 ∧
      ∀ i, commonHistoryRatio ratio ≤ ratio i := by
  classical
  let total := ∑ i, 1 / ratio i
  have nonneg : 0 ≤ total := Finset.sum_nonneg (fun i _ => (one_div_pos.mpr (positive i)).le)
  have den : 0 < 1 + total := by linarith only [nonneg]
  refine ⟨one_div_pos.mpr den,?_,?_⟩
  · apply (div_le_iff₀ den).mpr
    simpa only [one_mul] using le_add_of_nonneg_right nonneg
  · intro i
    have each : 1 / ratio i ≤ total := Finset.single_le_sum
      (fun j _ => (one_div_pos.mpr (positive j)).le) (Finset.mem_univ i)
    have paid := mul_le_mul_of_nonneg_left each (positive i).le
    rw [mul_one_div_cancel (positive i).ne'] at paid
    apply (div_le_iff₀ den).mpr
    exact paid.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (positive i).le)

/-- One pre-state entry works for all band ratios, with their actual
exponent beta / levels. The supplied ratios are just prior numbers. -/
theorem common_history_band_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (ratio : Fin levels → ℝ) (positive : ∀ i, 0 < ratio i) :
    ∃ limit : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        0 ≤ bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ∧
        bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ≤ ratio i := by
  have common := common_history_ratio ratio positive
  obtain ⟨lp,small,paid⟩ := fixedSourceThreshold_spec (K:=1) zero_le_one
    (step_range par levelsPositive).1 common.1
  refine ⟨⟨_,lp⟩,?_⟩
  intro h hp within
  have unit : h ≤ 1 := within.trans small.le
  have power : h^stepExponent par levels ≤ commonHistoryRatio ratio := by
    simpa only [one_mul,pow_one,mul_one] using
      paid h 1 hp within one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl
  refine ⟨unit,?_⟩
  intro i
  have width : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have next : 0 < bandWidth par levels h (i.val+1) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  refine ⟨div_nonneg next.le width.le,?_⟩
  apply (div_le_iff₀ width).mpr
  rw [(band_step par levelsPositive hp unit i.val).2.2.2.2.2,
    mul_comm (ratio i) (bandWidth par levels h i.val)]
  exact mul_le_mul_of_nonneg_left (power.trans (common.2.2 i)) width.le

/-- Each level may have its own degree and its own tail prices. The
same selected entry pays every signed polynomial tail by one half. -/
theorem history_band_tail_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (degree : Fin levels → ℕ) (fee : ∀ i, Fin (degree i) → ℝ)
    (nonneg : ∀ i j, 0 ≤ fee i j) :
    ∃ limit : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        bandWidth par levels h (i.val+1) ≤ bandWidth par levels h i.val ∧
        (bandWidth par levels h (i.val+1) / bandWidth par levels h i.val) *
          (∑ j, fee i j) ≤ 1/2 := by
  obtain ⟨limit,paid⟩ := common_history_band_entry par levelsPositive
    (fun i => historyReserveRatio (fee i)) (fun i => (history_reserve_ratio (fee i) (nonneg i)).1)
  refine ⟨limit,?_⟩
  intro h hp within
  obtain ⟨unit,each⟩ := paid h hp within
  refine ⟨unit,?_⟩
  intro i
  have bill := (history_reserve_ratio (fee i) (nonneg i)).2 _ (each i).1 (each i).2
  have width : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  exact ⟨(div_le_one width).mp bill.1,bill.2⟩

/-- The labelled wavelengths and lattice pitches are the actual scheduled
ones. This supplies the closed price interval of the full product, not a
Bool label reconstructed after the angle draw. -/
theorem scheduled_wave_bounds {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) (i : Fin (levels+1)) :
    let x := blockExponent stage+2*stepExponent par levels*i.val
    let d := bandWidth par levels h i.val
    x∈Icc (blockExponent stage) (blockExponent stage+2*par.β) ∧
    0<d*h^par.β ∧ d^2=h^x ∧
    d^2∈Icc (h^(blockExponent stage+2*par.β)) (h^blockExponent stage) := by
  intro x d
  have maxIndex : (i.val:ℝ)≤levels := by
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have stepNN : 0≤stepExponent par levels := (step_range par levelsPositive).1.le
  have flight : stepExponent par levels*(i.val:ℝ)≤par.β := calc
    _ ≤ stepExponent par levels*(levels:ℝ) := mul_le_mul_of_nonneg_left maxIndex stepNN
    _ = par.β := by unfold stepExponent; exact div_mul_cancel₀ _ (by exact_mod_cast levelsPositive.ne')
  have range : x∈Icc (blockExponent stage) (blockExponent stage+2*par.β) := by
    dsimp only [x]
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · nlinarith only [flight]
  have size : 0<d := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have square : d^2=h^x := Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  exact ⟨range,mul_pos size (Real.rpow_pos_of_pos hp _),square,square.symm ▸
    ⟨Real.rpow_le_rpow_of_exponent_ge hp small range.2,
      Real.rpow_le_rpow_of_exponent_ge hp small range.1⟩⟩

#print axioms scheduled_wave_bounds

/-- The entry for retuning uses the original finite schedule twice:
the consecutive price controls the change of the density, and the
original local entry pays the same signed return at each attained width.
The clocks keep the already selected angular radius and loss factors. -/
theorem common_draw_history_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (degree : Fin levels → ℕ) (tailFee : ∀ i, Fin (degree i) → ℝ)
    (nonneg : ∀ i j, 0 ≤ tailFee i j) (localCap : Fin levels → {r : ℝ // 0 < r})
    (foldFee : Fin levels → ℝ) :
    ∃ gate : {r : ℝ // 0 < r}, ∀ h : ℝ, 0<h → h≤(gate:ℝ) → h≤1 ∧
      ∀ i : Fin levels,
        let t:=h^localPower par levels i.val
        let P:=commonDrawParameters par levelsPositive i.val
        let old:=bandWidth par levels h i.val
        let next:=bandWidth par levels h (i.val+1)
        0<t ∧ t≤(localCap i:ℝ) ∧ old=Real.sqrt (t^blockExponent stage) ∧
        t^P.β=h^par.β ∧ t^P.η=h^par.η ∧ t^P.detLoss=h^par.detLoss ∧
        next≤old ∧ (next/old)*(∑ j,tailFee i j)≤1/2 ∧
        foldFee i*t^(blockExponent stage/640)≤h^(blockExponent stage/4096) := by
  obtain ⟨tailGate,tail⟩:=history_band_tail_entry par levelsPositive degree tailFee nonneg
  obtain ⟨returnGate,paid⟩:=band_entry par levelsPositive localCap foldFee
  refine ⟨⟨min (tailGate:ℝ) (returnGate:ℝ),lt_min tailGate.property returnGate.property⟩,?_⟩
  intro h hp fit
  obtain ⟨hOne,tailAt⟩:=tail h hp (fit.trans (min_le_left _ _))
  obtain ⟨_,returnAt⟩:=paid h hp (fit.trans (min_le_right _ _))
  refine ⟨hOne,?_⟩
  intro i t P old next
  obtain ⟨pos,_,width,beta,eta,det⟩:=commonDraw_band par levelsPositive hp hOne i.val
  exact ⟨pos,(returnAt i).1,width,beta,eta,det,(tailAt i).1,(tailAt i).2,(returnAt i).2⟩

#print axioms common_draw_history_entry

/-- The wider comparison window spends J actual powers of the ratio of
widths. The retained loss slice leaves a positive reserve, so even a small
prescribed first-mean coefficient is adequate before h and the rooms. -/
theorem history_normal_promotion_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (J : ℕ) (pitch : (J:ℝ)*par.β≤blockExponent stage/160)
    (cost fee : ℝ) (costNN : 0≤cost) (feePos : 0<fee) :
    ∃ entry : {r : ℝ // 0 < r}, ∀ h : ℝ, 0<h → h≤(entry:ℝ) → h≤1 ∧
      ∀ i : Fin (levels+1),
      cost*(max 1 (Real.sqrt (h^blockExponent stage)/bandWidth par levels h i.val))^J
        ≤ fee*(h^(blockExponent stage+2*par.β))^(-1:ℝ) := by
  let e:=blockExponent stage
  have ep:0<e:=blockExponent_pos stage
  have book:=fixedSourceThreshold_spec costNN (half_pos ep) feePos
  refine ⟨⟨_,book.1⟩,?_⟩
  intro h hp enter
  have hOne:h≤1:=enter.trans book.2.1.le
  have charged:cost*h^(e/2)≤fee:=by
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      book.2.2 h 1 hp enter one_pos le_rfl 1 le_rfl cost costNN le_rfl
  refine ⟨hOne,?_⟩
  intro i
  let x:=e+2*stepExponent par levels*i.val
  let d:=bandWidth par levels h i.val
  have actual:=scheduled_wave_bounds par levelsPositive hp hOne i
  have halfClock : Real.sqrt (h^e)=h^(e/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le];congr 1;ring
  have halfLocal : d=h^(x/2) := by
    change Real.sqrt (h^x)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le];congr 1;ring
  have ceiling : x≤e+2*par.β := actual.1.2
  have ratio : Real.sqrt (h^e)/d≤h^(-par.β) := by
    rw [halfClock,halfLocal,←Real.rpow_sub hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hOne (by linarith only [ceiling])
  have one : 1≤h^(-par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp hOne
      (show -par.β≤0 from neg_nonpos.mpr par.beta_pos.le)
  have lift : (max 1 (Real.sqrt (h^e)/d))^J≤h^(-((J:ℝ)*par.β)) := calc
    _ ≤ (h^(-par.β))^J := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le one ratio) _
    _ = _ := by rw [←Real.rpow_mul_natCast hp.le];congr 1;ring
  have δpos : 0<h^(e+2*par.β) := Real.rpow_pos_of_pos hp _
  change cost*(max 1 (Real.sqrt (h^e)/d))^J≤fee*(h^(e+2*par.β))^(-1:ℝ)
  rw [Real.rpow_neg_one,←div_eq_mul_inv]
  apply (le_div_iff₀ δpos).2
  calc
    _ ≤ (cost*h^(-((J:ℝ)*par.β)))*h^(e+2*par.β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lift costNN) δpos.le
    _ = cost*h^(e+2*par.β-(J:ℝ)*par.β) := by
      rw [mul_assoc,←Real.rpow_add hp]
      congr 2
      ring
    _ ≤ cost*h^(e/2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hp hOne
        (by linarith only [pitch,ep,par.beta_pos])) costNN
    _ ≤ _ := charged

#print axioms history_normal_promotion_entry

#print axioms common_history_ratio
#print axioms common_history_band_entry
#print axioms history_band_tail_entry
end CriticalEmbedding.Endpoint
