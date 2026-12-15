import CriticalEmbedding.Convergence.PhysicalAppendedMixedBand
import CriticalEmbedding.Convergence.PhysicalAppendedIncidentRooms

/-! Carry the mixed radius price from the first actual owner to the
observing cell. The tensor and coordinate maps are not changed. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1 Correction.IntegerCarriers
open Convergence Convergence.Smoothing Convergence.FreshRegister MeasureTheory
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M L : Type*} [Fintype L] [DecidableEq L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
open Convergence.FourthPolarization Installation.FiniteInstallationFamily


/-- The coefficient in the two-radius test is ρ², not ρ^n. The radius
cutoffs below are exactly those of the old and fresh physical placements. -/
theorem mixed_reference_threshold (n stage : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (C lip F₀ : ℝ) (cp : 0 < C) (nonneg : 0 ≤ lip) (cost : 0 ≤ F₀) :
    ∃ entry : Pos, ∀ h : ℝ, 0 < h → h ≤ 1 → h ≤ (entry:ℝ) →
    let par := physicalSamplingParameters n stage K hk
    let e := blockExponent stage
    let σ := fourthExitSlope stage
    let wb := 33*h^(e/2-e/640)/128
    let d := Real.sqrt (h^(e+2*σ))
    let ρ := h^(2*σ)
    let Δ := (ρ^2*h^par.η)/C
    0 < wb ∧ wb ≤ 1 ∧ d ≤ wb ∧
    (∀ v, 0 ≤ v → v ≤ h^e → Real.sqrt v / wb ≤ Δ/2) ∧
    ∀ cut : ℝ, (cut ≤ Real.sqrt (n:ℝ)*(Real.sqrt (h^e)*(2/h^par.β)) ∨
      cut ≤ d*(2/(2*Real.sqrt (h^par.β)))) →
    F₀*((lip*d+cut)/wb) ≤ ρ^2*h^par.η := by
  let par := physicalSamplingParameters n stage K hk
  let e := blockExponent stage
  let σ := fourthExitSlope stage
  let μ := par.η + 4*σ
  let gap := e/640-par.β-μ
  let span := lip+2*Real.sqrt (n:ℝ)+1
  let rate := ((F₀*span+2*C+1)*128)/33
  have sp : 0 < span := by unfold span; positivity
  have rp : 0 < rate := by unfold rate; positivity
  have ep : 0 < e := blockExponent_pos stage
  have ng : 0 < σ := (fourthExitSlope_spec stage).1
  have fine : 2*par.β ≤ e/4096 := par.fine_width
  have gapPos : 0 < gap := by
    have total : μ ≤ (32/10000)*e/4 :=
      (fourth_site_determinant_budget n stage K hk (h:=1) one_pos).2
    unfold gap
    linarith only [ep,fine,total]
  refine ⟨⟨(rate⁻¹)^gap⁻¹,Real.rpow_pos_of_pos (inv_pos.mpr rp) _⟩,?_⟩
  intro h hp small under P E₀ slope wb d ρ Δ
  have positive : 0 < wb := by unfold wb; positivity
  have thin : wb ≤ 1 := by
    have v := Real.rpow_le_one hp.le small (show 0 ≤ e/2-e/640 by linarith only [ep])
    change 33*h^(e/2-e/640)/128 ≤ (1:ℝ)
    linarith
  have exposure : h^gap ≤ rate⁻¹ := by
    refine (Real.rpow_le_rpow hp.le under gapPos.le).trans_eq ?_
    change ((rate⁻¹)^gap⁻¹)^gap = _
    rw [←Real.rpow_mul (inv_pos.mpr rp).le,inv_mul_cancel₀ gapPos.ne',Real.rpow_one]
  have pay : rate*h^gap ≤ 1 :=
    (mul_le_mul_of_nonneg_left exposure rp.le).trans_eq (mul_inv_cancel₀ rp.ne')
  have ratio := (fourth_site_determinant_budget n stage K hk hp).1
  change ρ^2*h^par.η = h^μ at ratio
  let t := h^(e/2-par.β)
  have tp : 0 < t := Real.rpow_pos_of_pos hp _
  have identity : t = h^gap*(h^μ*h^(e/2-e/640)) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    unfold t gap
    congr 1; ring
  have weighted : (F₀*span+2*C+1)*(t/wb) ≤ ρ^2*h^par.η := by
    rw [ratio,←mul_div_assoc]
    apply (div_le_iff₀ positive).mpr
    calc
      _ = (rate*h^gap)*(h^μ*wb) := by
        rw [identity]
        change _ = (rate*h^gap)*(h^μ*(33*h^(e/2-e/640)/128))
        unfold rate
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) pay
  have fast : Real.sqrt (h^e) ≤ t := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp small (by linarith only [par.beta_pos])
  have lower : d ≤ Real.sqrt (h^e) := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge hp small (by
      change e ≤ e+2*σ; linarith only [ng]))
  have water : t ≤ wb := by
    rw [identity]
    change _ ≤ 33*h^(e/2-e/640)/128
    have hm : h^μ ≤ 1 := Real.rpow_le_one hp.le small
      (by unfold μ; linarith only [par.eta_pos,ng])
    have mg : h^gap ≤ 33/128 := exposure.trans (by
      rw [←one_div,div_le_iff₀ rp]
      unfold rate
      linarith only [mul_nonneg cost sp.le,cp])
    exact (mul_le_mul mg (mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) hm)
      (by positivity) (by norm_num)).trans_eq (by ring)
  refine ⟨positive,thin,(lower.trans fast).trans water,?_,?_⟩
  · intro v _ live
    have side := (Real.sqrt_le_sqrt live).trans fast
    change Real.sqrt v / wb ≤ (ρ^2*h^par.η/C)/2
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ cp]
    calc
      _ = (2*C)*(Real.sqrt v/wb) := by ring
      _ ≤ (F₀*span+2*C+1)*(t/wb) := mul_le_mul
        ((le_add_of_nonneg_left (mul_nonneg cost sp.le)).trans (le_add_of_nonneg_right zero_le_one))
        (div_le_div_of_nonneg_right side positive.le) (by positivity) (by positivity)
      _ ≤ _ := weighted
  intro cut bound
  have diff : Real.sqrt (h^e)/h^par.β = t := by
    rw [Real.sqrt_eq_rpow, ←Real.rpow_mul hp.le,← Real.rpow_sub hp]
    unfold t
    congr 1; ring
  have shift : cut ≤ (2*Real.sqrt (n:ℝ)+1)*t := by
    change cut ≤ Real.sqrt (n:ℝ)*(Real.sqrt (h^e)*(2/h^par.β)) ∨
      cut ≤ d*(2/(2*Real.sqrt (h^par.β))) at bound
    rcases bound with left|right
    · refine left.trans ?_
      calc
        _ = 2*Real.sqrt (n:ℝ)*t := by rw [←diff]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) tp.le
    have bot : 0 < h^par.β := Real.rpow_pos_of_pos hp _
    have square : h^par.β ≤ Real.sqrt (h^par.β) := by
      have z := Real.sqrt_le_sqrt (Real.rpow_le_one hp.le small par.beta_pos.le)
      rw [Real.sqrt_one] at z
      exact (Real.sq_sqrt bot.le).symm.le.trans
        (by rw [sq]; exact mul_le_of_le_one_right (Real.sqrt_nonneg _) z)
    refine right.trans ?_
    calc
      _ = d/Real.sqrt (h^par.β) := by
        have rz : 0 < Real.sqrt (h^par.β) := Real.sqrt_pos.mpr bot
        field_simp
      _ ≤ Real.sqrt (h^e)/h^par.β := 
        (div_le_div_of_nonneg_right lower (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) bot square)
      _ = t := diff
      _ ≤ _ := le_mul_of_one_le_left tp.le (le_add_of_nonneg_left (by positivity))
  have total : lip*d+cut ≤ span*t := by
    unfold span
    rw [add_assoc,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (lower.trans fast) nonneg) shift
  calc
    _ ≤ F₀*(span*t/wb) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right total positive.le) cost
    _ = F₀*span*(t/wb) := by ring
    _ ≤ (F₀*span+2*C+1)*(t/wb) := mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (show 0 ≤ 2*C by positivity)).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ ≤ _ := weighted
#print axioms mixed_reference_threshold

/-- The two rates are paid before the amplitude. A later source row B
can be N.row at the chosen center, and its kernel and its physical
covectors are retained. The primitive reference determinant lower bound
and the actual per-chart change rates remain inputs. -/
theorem mixed_registered_contact (atlas : BufferedScalarAtlas L n M)
    (stage : ℕ) (K : ℝ) (hk : 0 ≤ K)
    (C rowRate rayRate : ℝ) (cp : 0 < C)
    (row0 : 0 ≤ rowRate) (ray0 : 0 ≤ rayRate) :
    ∃ entry : Pos, ∀ site : Site, site.atlas = atlas → site.amplitude ≤ (entry:ℝ) →
    let h := site.amplitude
    let par := physicalSamplingParameters n stage K hk
    let σ := fourthExitSlope stage
    let e := blockExponent stage
    let wb := 33*h^(e/2-e/640)/128
    let d := Real.sqrt (h^(e+2*σ))
    let ρ := h^(2*σ)
    let Δ := (ρ^2*h^par.η)/C
    0 < wb ∧ wb ≤ 1 ∧ d ≤ wb ∧
    (∀ v, h^(e+2*σ) ≤ v → v ≤ h^e →
      Real.sqrt v / wb ≤ Δ/2 ∧ (site.fourthExit stage).δ ≤ v ∧ v ≤ 1 ∧ 0 < Δ ∧
      (site.fourthExit stage).δ^(1/2:ℝ) ≤ C*Δ ∧
      v/(Real.sqrt v*Δ) ≤ C*h^(physicalFeedbackGain stage)) ∧
    ∀ {m : ℕ} {A : Type*} {collar : PrefixChartCollars site.atlas m} {opens : A → Set M}
      {rooms : FundedPolarChartCover site.atlas collar opens} (p : FourthOwners rooms)
      {I₀ : Type*} (owner : I₀ → L) (mask : I₀ → M → ℝ),
    (∀ i, tsupport (mask i) ⊆ (site.chart (owner i)).symm '' site.obs (owner i)) →
    ∀ (o : L → X) (b : Pos), (b:ℝ) ≤ d → ∀ (a : L) (k : Fin n → ℤ),
    let B₀ := tsupport (physicalGridMask p.atlas site.center site.scale o b a k)
    ∀ l, ∀ x ∈ B₀, x ∈ tsupport (mask l) →
         ∀ y ∈ B₀, y ∈ tsupport (mask l) →
    ∀ (center : X) (cut : ℝ),
    (cut ≤ Real.sqrt (n:ℝ)*(Real.sqrt (h^e)*(2/h^par.β)) ∨
      cut ≤ d*(2/(2*Real.sqrt (h^par.β)))) →
    site.chart (owner l) y ∈ Metric.closedBall center cut →
    let offset := ‖site.chart (owner l) x - center‖
    ∀ (piv row chartFee rowFee : ℝ), 0 ≤ rowFee → (piv*row)*wb ≤ rowRate →
    let motion := piv*(row*offset)
    ∀ ξ ζ : StrongDual ℝ X, ‖ξ-ζ‖ ≤ rayRate*(offset/wb) →
    motion ≤ 1 ∧
    ∀ {S F J : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup S]
      [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
      (tensor : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
      (basis : Module.Basis J ℝ F) {q : ℕ} (B : S →L[ℝ] E q)
      (reading : B.ker ≃ₗᵢ[ℝ] F),
      rowFee * (chartFee*(2/C)+1) * ρ^2 * h^par.η ≤
        |(materialGridCenterMatrix tensor dual basis B reading ξ).det| →
      rowFee * (chartFee*(2*Δ)+motion+‖ξ-ζ‖) ≤
        |(materialGridCenterMatrix tensor dual basis B reading ξ).det| := by
  obtain ⟨D₀,pos,lip⟩ := FourthOwners.native_diameter atlas
  let size := D₀ * (2*(Real.sqrt (n:ℝ)+1))
  have size0 : 0 ≤ size := by unfold size; positivity
  obtain ⟨entry,gate⟩ := mixed_reference_threshold n stage K hk C size
    (rowRate+rayRate) cp size0 (add_nonneg row0 ray0)
  refine ⟨entry,?_⟩
  intro site same under h par σ e wb d ρ Δ
  subst atlas
  obtain ⟨wp,thin,small,relative,drift⟩ :=
    gate site.amplitude site.positive site.small under
  have ratio : ρ^2*h^par.η = h^(par.η+4*σ) :=
    (fourth_site_determinant_budget n stage K hk site.positive).1
  have floor : h^(par.η+4*σ) ≤ C*Δ := by
    rw [←ratio]
    unfold Δ
    exact (mul_div_cancel₀ _ cp.ne').symm.le
  refine ⟨wp,thin,small,?_,?_⟩
  · intro v lo hi
    exact ⟨relative v ((Real.rpow_nonneg site.positive.le _).trans lo) hi,
      mixed_fast_band n stage K hk site.positive site.small cp floor lo hi⟩
  intro m A collar opens rooms p I₀ owner mask spot o b mesh a k B₀ l x hx mx y hy my
    center cut cover reach offset piv row chartFee rowFee fee rate motion ξ ζ shift
  have sep : dist (site.chart (owner l) x) (site.chart (owner l) y) ≤ size*d := by
    have dist₀ := FourthOwners.live_diameter site p o b a k D₀ pos (lip site.center site.scale)
      mask owner spot l x hx mx y hy my
    refine dist₀.trans ?_
    calc
      _ = size*(b:ℝ) := by unfold size materialGridRadius; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mesh size0
  have radius : offset ≤ size*d+cut := by
    rw [show offset = dist (site.chart (owner l) x) center from (dist_eq_norm _ _).symm]
    exact (dist_triangle _ (site.chart (owner l) y) _).trans
      (add_le_add sep (Metric.mem_closedBall.mp reach))
  have value : 0 ≤ offset := norm_nonneg _
  have mfee : motion ≤ rowRate*(offset/wb) := by
    calc
      _ = ((piv*row)*wb)*(offset/wb) := by
        unfold motion
        rw [mul_assoc (piv*row) wb, mul_div_cancel₀ _ (show wb ≠ 0 from wp.ne'), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right rate (div_nonneg value wp.le)
  have total : motion+‖ξ-ζ‖ ≤ ρ^2*h^par.η := by
    refine (add_le_add mfee shift).trans ?_
    rw [←add_mul]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right radius wp.le)
      (add_nonneg row0 ray0)).trans (drift cut cover)
  constructor
  · have one : ρ^2*h^par.η ≤ 1 := by
      rw [ratio]
      exact Real.rpow_le_one site.positive.le site.small
        (add_nonneg par.eta_pos.le (mul_nonneg (by norm_num) (fourthExitSlope_spec stage).1.le))
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (total.trans one)
  intro S F J _ _ _ _ _ _ _ tensor dual basis q B reading bill
  calc
    _ = rowFee * (chartFee*(2*Δ)+(motion+‖ξ-ζ‖)) := by rw [add_assoc]
    _ ≤ rowFee * (chartFee*(2*Δ)+(ρ^2*h^par.η)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl total) fee
    _ = rowFee * (chartFee*(2/C)+1) * ρ^2 * h^par.η := by unfold Δ; ring
    _ ≤ _ := bill
#print axioms mixed_registered_contact
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
