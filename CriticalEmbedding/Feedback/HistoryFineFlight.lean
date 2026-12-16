import CriticalEmbedding.Feedback.HistoryVisitMasks
import CriticalEmbedding.Feedback.HistoryGaussianColumn
import CriticalEmbedding.Feedback.DrawScale

/-! # A centred room for the forced Hermite solve

The clock mesh, open room and successive cutoffs are chosen directly
from the Gaussian node. Both the window constant and all cutoff prices
are fixed before choosing the state, the sheet or its angular atom. -/

noncomputable section
open Set Filter Metric Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Topology ContDiff BigOperators NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Endpoint.GaussianPrimary Convergence Convergence.Smoothing Installation
open CriticalEmbedding.Feedback
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

variable {n stage : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

/-- A radius wide enough for every visit also fits the charged scale
with exponent 7e/5120. The extra room comes from β ≤ e/8192. -/
theorem history_fine_radius (par : PhysicalFeedbackParameters n stage) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ limit →
      let e := blockExponent stage
      let w := 33*h^(e/2-e/640)/128
      let gain := 7*(e/5120)
      ∀ d : Pos, (d:ℝ) ≤ Real.sqrt (h^e) →
        let d₀ := registeredPrimaryWidth d
        let r₁ := (d₀:ℝ)/h^par.β
        h ≤ 1 ∧ 0 < w ∧ w ≤ 1 ∧ (d₀:ℝ) ≤ r₁ ∧ r₁ ≤ w ∧
          r₁ ≤ 8*w*h^gain ∧
          ∀ z c : X, c ∈ closedBall z (4*w) →
            ball c (2*r₁) ⊆ closedBall z (16*w) := by
  obtain ⟨limit,run⟩ := draw_room_entry par 2
  refine ⟨limit,?_⟩
  intro h hp small e w gain d width d₀ r₁
  obtain ⟨unit,wp,ws,_,gs,room⟩ := run h hp small
  have ep : 0 < e := blockExponent_pos _
  have bp : 0 < h^par.β := Real.rpow_pos_of_pos hp _
  have twice : (d₀:ℝ) ≤ 2*(d:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq d,d.property,sq_nonneg (d:ℝ)]
  have bounds : (d₀:ℝ) ≤ r₁ :=
    (le_div_iff₀ bp).mpr (mul_le_of_le_one_right d₀.property.le
      (Real.rpow_le_one hp.le unit par.beta_pos.le))
  have radius : r₁ ≤ w := by
    have step : r₁ ≤ (d:ℝ)*(2/h^par.β) := by
      rw [← mul_div_assoc,mul_comm (d:ℝ)]
      exact div_le_div_of_nonneg_right twice bp.le
    exact (div_le_one wp).mp (((room d width).2.2 _ step).1.trans gs)
  have mass : r₁ ≤ 8*w*h^gain := by
    have half : Real.sqrt (h^e) = h^(e/2) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show e*(1/2:ℝ) = e/2 by ring]
    have exp : e/2-e/640+gain+par.β ≤ e/2 := by
      have fine : 2*par.β ≤ e/4096 := par.fine_width
      unfold gain
      linarith only [ep,fine]
    apply (div_le_iff₀ bp).mpr
    calc
      _ ≤ 2*(d:ℝ) := twice
      _ ≤ 2*h^(e/2) := mul_le_mul_of_nonneg_left (width.trans_eq half) (by norm_num)
      _ ≤ (8*33/128)*h^(e/2-e/640+gain+par.β) := mul_le_mul (by norm_num)
        (Real.rpow_le_rpow_of_exponent_ge hp unit exp) (Real.rpow_nonneg hp.le _) (by norm_num)
      _ = _ := by
        rw [Real.rpow_add hp,Real.rpow_add hp]
        unfold w
        ring
  refine ⟨unit,wp,ws,bounds,radius,mass,?_⟩
  intro z c hc x hx
  have h₁ : dist x c < 2*r₁ := mem_ball.mp hx
  have h₂ : dist c z ≤ 4*w := mem_closedBall.mp hc
  exact mem_closedBall.mpr ((dist_triangle x c z).trans
    (by linarith only [h₁,h₂,radius,show 0 < w from wp]))

#print axioms history_fine_radius

/-- Extend the finite prefix constantly. The all-natural-number
regularity requirements therefore have the very same finite prices. -/
def historyFineMask (ℓ : ℕ) (z : X) (w : Pos) (ρ : ℝ) (p : ℕ) :=
  historyVisitMask z w ρ (min p ℓ)

theorem history_fine_masks (n ℓ need : ℕ) :
    ∃ Cχ ≥ (1:ℝ), ∀ (grade : ℕ → ℕ), (∀ p, grade p ≤ need) →
    ∀ (z : CriticalEmbedding.E n) (w : Pos) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      let d₀ := registeredPrimaryWidth w
      let r₁ := (d₀:ℝ)/ρ
      let U₀ := ball z (2*r₁)
      let χ := historyFineMask ℓ z w ρ
      let K := primaryCutoffBody (fun y => physicalGroundCutoff n (ρ • y)) z w
      (∀ p, HasCompactSupport (χ p)) ∧
      (∀ p, tsupport (χ p) ⊆ U₀) ∧ (∀ p, tsupport (χ p) ⊆ K) ∧
      (∀ p, ContDiff ℝ ∞ (χ p)) ∧
      (∀ p, ∀ O : Set (CriticalEmbedding.E n), ForcingJet (grade p+1) d₀ O O (χ p) Cχ) ∧
      (∀ p < ℓ, ∀ x ∈ tsupport (χ p), χ (p+1) x = 1) ∧
      (z ∉ U₀ → ∀ (p : ℕ) (y : CriticalEmbedding.E n), z+(d₀:ℝ) • y ∈ tsupport (χ p) →
        (1/4:ℝ)*ρ⁻¹ ≤ ‖y‖) ∧
      (∀ (p : ℕ) (y : CriticalEmbedding.E n), ‖y‖ < (1/4:ℝ)*ρ⁻¹ →
        χ p =ᶠ[𝓝 (z+(d₀:ℝ) • y)] (fun _ => 1)) ∧
      (∀ y : CriticalEmbedding.E n, ‖y‖ < (1/4:ℝ)*ρ⁻¹ →
        χ 0 =ᶠ[𝓝 (z+(w:ℝ) • y)] (fun _ => 1)) ∧ χ 0 z = 1 := by
  obtain ⟨C,one,paid⟩ := history_visit_price n ℓ (fun _ => need)
  refine ⟨C,one,?_⟩
  intro grade high z w ρ pos small d₀ r₁ U₀ χ K
  have inside (p : ℕ) : tsupport (χ p) ⊆ K := history_visit_body z w ρ (min p ℓ)
  have compact : IsCompact K := (history_column_body z w pos).1
  have radius : 0 < r₁ := div_pos d₀.property pos
  have zero : z ∈ U₀ := mem_ball_self (by linarith only [radius])
  have support (p : ℕ) : tsupport (χ p) ⊆ U₀ := by
    intro x hx
    have norm : ‖ρ • siteOffset d₀ x z‖ < 1 :=
      (history_visit_norm z w ρ (min p ℓ) hx).trans_lt (history_visit_radius _).2.1
    rw [siteOffset,norm_smul,norm_smul,Real.norm_of_nonneg pos.le,Real.norm_eq_abs,
      abs_inv,abs_of_pos d₀.property,← mul_assoc,← div_eq_mul_inv] at norm
    have le : ‖x-z‖ < r₁ := by
      have h : r₁⁻¹*‖x-z‖ < 1 := by
        unfold r₁
        rw [inv_div]
        exact norm
      simpa only [mul_one] using (inv_mul_lt_iff₀ radius).mp h
    exact mem_ball.mpr (by rw [dist_eq_norm]; linarith only [le,radius])
  have flat (p : ℕ) (y : CriticalEmbedding.E n) (hy : ‖y‖ < (1/4:ℝ)*ρ⁻¹) :
      χ p =ᶠ[𝓝 (z+(d₀:ℝ) • y)] fun _ => 1 := by
    have first : historyVisitMask z w ρ 0 =ᶠ[𝓝 (z+(d₀:ℝ) • y)] fun _ => 1 := by
      apply history_visit_plateau
      change ‖ρ • GaussianPrimary.offset z d₀ (z+(d₀:ℝ) • y)‖ < 1/4
      rw [GaussianPrimary.offset_centered d₀.property.ne',norm_smul,Real.norm_of_nonneg pos.le]
      rw [← div_eq_mul_inv,lt_div_iff₀ pos,mul_comm] at hy
      exact hy
    have all (j : ℕ) : historyVisitMask z w ρ j =ᶠ[𝓝 (z+(d₀:ℝ) • y)] fun _ => 1 := by
      induction j with
      | zero => exact first
      | succ j ih =>
        exact history_visit_nested z w ρ j (subset_tsupport _ (by
          change historyVisitMask z w ρ j (z+(d₀:ℝ) • y) ≠ 0
          rw [ih.eq_of_nhds]
          exact one_ne_zero))
    exact all (min p ℓ)
  refine ⟨fun p => compact.of_isClosed_subset (isClosed_tsupport _) (inside p),
    support,inside,fun p => history_visit_smooth z w ρ _,?_,?_,
    fun miss => (miss zero).elim,flat,fun _ hy => history_visit_core z w pos hy,?_⟩
  · intro p O
    have price := paid z w ρ ⟨pos.le,small⟩ O ⟨min p ℓ,Nat.lt_succ_of_le (min_le_right ..)⟩
    refine ⟨price.smooth,price.smooth.of_le (by simp),price.budget.2.1,?_⟩
    intro j hj x hx
    exact price.budget.2.2 j (hj.trans (Nat.succ_le_succ (high p))) x hx
  · intro p hp x hx
    change x ∈ tsupport (historyVisitMask z w ρ (min p ℓ)) at hx
    change historyVisitMask z w ρ (min (p+1) ℓ) x = 1
    rw [min_eq_left hp.le] at hx
    rw [min_eq_left (show p+1 ≤ ℓ from hp)]
    exact (history_visit_nested z w ρ p hx).eq_of_nhds
  · have hv := (flat 0 0 (by rw [norm_zero]; positivity)).eq_of_nhds
    simpa only [smul_zero,add_zero] using hv

/-- On the original W1 masks the thin tail uses the sampling beta
itself, not a band-to-band step exponent. The same plateau serves all
visits, including the constantly extended prefix. -/
theorem history_fine_native_tail
    (ℓ p : ℕ) (z : X) (w : Pos) {h β : ℝ}
    (hp : 0<h) (h₁ : h≤1) (bNN : 0≤β) :
    let ρ := h^β
    let d₀ := registeredPrimaryWidth w
    let I := ball z ((d₀:ℝ)*((1/4:ℝ)*ρ⁻¹))
    IsOpen I ∧
      (∀ j,∀ x∈I,historyFineMask ℓ z w ρ j x=1) ∧
      ∀ y:X,z+(d₀:ℝ) • y∉I→1≤((4:ℝ)^p*h^((p:ℝ)*β))*(1+‖y‖)^p := by
  intro ρ d₀ I
  have rp : 0<ρ := Real.rpow_pos_of_pos hp β
  have r₁ : ρ≤1 := Real.rpow_le_one hp.le h₁ bNN
  obtain ⟨_,_,_,_,_,_,_,flat,_,_⟩ :=
    (history_fine_masks n ℓ 0).choose_spec.2 (fun _ ↦ 0) (fun _ ↦ le_rfl) z w ρ rp r₁
  have distNorm (y:X) : dist (z+(d₀:ℝ) • y) z=(d₀:ℝ)*‖y‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg d₀.property.le]
  refine ⟨isOpen_ball,?_,?_⟩
  · intro j x hx
    let y := (d₀:ℝ)⁻¹ • (x-z)
    have back : z+(d₀:ℝ) • y=x := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ d₀.property.ne',one_smul]
      abel
    rw [←back] at hx ⊢
    have hit : (d₀:ℝ)*‖y‖<(d₀:ℝ)*((1/4:ℝ)*ρ⁻¹) := by
      simpa only [I,mem_ball,distNorm] using hx
    exact (flat j y ((mul_lt_mul_left₀ d₀.property).1 hit)).eq_of_nhds
  · intro y miss
    have far : (1/4:ℝ)*ρ⁻¹≤‖y‖ := by
      have h := not_lt.mp (show ¬ (d₀:ℝ)*‖y‖<(d₀:ℝ)*((1/4:ℝ)*ρ⁻¹) from by
        simpa only [I,mem_ball,distNorm] using miss)
      exact (mul_le_mul_left₀ d₀.property).1 h
    have product := mul_le_mul_of_nonneg_right far rp.le
    rw [show ((1/4:ℝ)*ρ⁻¹)*ρ=1/4 by field_simp [rp.ne']] at product
    have one : 1≤4*ρ*(1+‖y‖) := by nlinarith only [product,rp]
    have result : 1≤(4*ρ*(1+‖y‖))^p := one_le_pow₀ one
    rw [mul_pow,mul_pow] at result
    have power : ρ^p=h^((p:ℝ)*β) := by
      dsimp only [ρ]
      rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
      congr 1 <;> ring
    simpa only [power] using result

#print axioms history_fine_native_tail

/-- Buy the two genuinely different cutoffs for a native W1 tape. The
physical cutoff is exactly the original finite history. The auxiliary
wide cutoff is a deterministic unit history bump used only to extend
coefficients. Its support lies inside the bought wide ball. -/
theorem history_fine_native_tape_gates (n ℓ need:ℕ) :
    ∃ Cχ Cκ:ℝ,1≤Cχ ∧ 1≤Cκ ∧
    ∀ (z:CriticalEmbedding.E n) (w b:Pos) {h β:ℝ},0<h→h≤1→0≤β→
    let ρ := h^β
    let d₀ := registeredPrimaryWidth w
    let I := ball z ((b:ℝ)/4)
    let I₀ := ball z ((d₀:ℝ)*((1/4:ℝ)*ρ⁻¹))
    let χ := historyFineMask ℓ z w ρ
    (d₀:ℝ)/ρ≤(b:ℝ)/8 →
    ∃ κ : CriticalEmbedding.E n→ℝ,
      IsOpen I ∧ IsOpen I₀ ∧ z∈I ∧
      tsupport κ⊆closedBall z (b:ℝ) ∧ (∀ x∈I,κ x=1) ∧
      ForcingJet (need+2) b univ univ κ Cκ ∧
      (∀ p,ForcingJet (need+1) d₀ univ univ (χ p) Cχ) ∧
      (∀ p,tsupport (χ p)⊆I) ∧ (∀ p,tsupport (χ p)⊆closedBall z (b:ℝ)) ∧
      ∀ p,∀ x∈I₀,χ p x=1 := by
  obtain ⟨Cχ,cχ,native⟩ := history_fine_masks n ℓ need
  obtain ⟨Cκ,cκ,extended⟩ := history_fine_masks n 0 (need+1)
  refine ⟨Cχ,Cκ,cχ,cκ,?_⟩
  intro z w b h β hp h1 bNN ρ d₀ I I₀ χ narrow
  have rp : 0<ρ := Real.rpow_pos_of_pos hp β
  have r₁ : ρ≤1 := Real.rpow_le_one hp.le h1 bNN
  obtain ⟨_,supportχ,_,_,jetsχ,_,_,_⟩ :=
    native (fun _ ↦ need) (fun _ ↦ le_rfl) z w ρ rp r₁
  let s : Pos := ⟨(b:ℝ)/Real.sqrt 2,div_pos b.property (Real.sqrt_pos.2 (by norm_num))⟩
  have same : registeredPrimaryWidth s=b := by
    apply Subtype.ext
    have ms := registeredPrimaryWidth_sq s
    have sb : 2*(s:ℝ)^2=(b:ℝ)^2 := by
      dsimp only [s]
      rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      ring
    have fact : ((registeredPrimaryWidth s:ℝ)-(b:ℝ))*((registeredPrimaryWidth s:ℝ)+(b:ℝ))=0 := by
      rw [sb] at ms
      nlinarith only [ms]
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_right (add_pos (registeredPrimaryWidth s).property b.property).ne')
  let κ := historyFineMask 0 z s 1 0
  obtain ⟨_,_,_,_,jetsκ,_,_,flatκ,_,_⟩ :=
    extended (fun _ ↦ need+1) (fun _ ↦ le_rfl) z s 1 zero_lt_one le_rfl
  have kp : ForcingJet (need+2) b univ univ κ Cκ := by
    have h := jetsκ 0 univ
    rw [same] at h
    exact h
  have thick (y:CriticalEmbedding.E n) :
      dist (z+(b:ℝ) • y) z=(b:ℝ)*‖y‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg b.property.le]
  have flatWide (x:CriticalEmbedding.E n) (hx:x∈I) : κ x=1 := by
    let y := (b:ℝ)⁻¹ • (x-z)
    have back : z+(b:ℝ) • y=x := by
      dsimp only [y]
      rw [smul_smul,mul_inv_cancel₀ b.property.ne',one_smul]
      abel
    have hit : (b:ℝ)*‖y‖ < (b:ℝ)*(1/4) := by
      rw [←back] at hx
      simpa only [I,mem_ball,thick,div_eq_mul_inv,one_mul] using hx
    have f := flatκ 0 y (by simpa only [inv_one,mul_one] using (mul_lt_mul_left₀ b.property).1 hit)
    rw [same,back] at f
    exact f.eq_of_nhds
  have insideκ : tsupport κ⊆closedBall z (b:ℝ) := by
    intro x hx
    change x∈tsupport (historyVisitMask z s 1 0) at hx
    have norm := (history_visit_norm z s 1 0 hx).trans (history_visit_radius _).2.1.le
    rw [same] at norm
    rw [one_smul,siteOffset,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr b.property.le)] at norm
    exact mem_closedBall.mpr (by
      rw [dist_eq_norm]
      simpa only [mul_one] using (inv_mul_le_iff₀ b.property).1 norm)
  have insideχ (p:ℕ) : tsupport (χ p)⊆I :=
    (supportχ p).trans (ball_subset_ball (by dsimp only [I]; linarith only [narrow]))
  obtain ⟨_,flatχ,_⟩ := history_fine_native_tail ℓ 0 z w hp h1 bNN
  exact ⟨κ,isOpen_ball,isOpen_ball,mem_ball_self (by positivity),insideκ,flatWide,kp,
    fun p ↦ jetsχ p univ,insideχ,fun p ↦ (insideχ p).trans
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp only [I]; linarith only [b.property]))),flatχ⟩

/-- The measured Gaussian width fits the wide auxiliary plateau at an
amplitude fixed before the original sampling. In particular the original
thin mask is not taken at the width of a different chart. -/
theorem native_history_wide_clearance (par:PhysicalFeedbackParameters n stage) :
    ∃ cap:Pos,∀ (h:ℝ) (d₀ b:Pos),0<h→h≤(cap:ℝ)→
      (d₀:ℝ)≤2*h^(blockExponent stage/2)→
      (b:ℝ)=33*h^(blockExponent stage/2-blockExponent stage/640)/128 →
      (d₀:ℝ)/h^par.β≤(b:ℝ)/8 := by
  let E := blockExponent stage
  let δ := E/640-par.β
  have ep : 0<E := blockExponent_pos stage
  have δp : 0<δ := by
    dsimp only [δ,E] at *
    linarith only [par.fine_width,ep]
  let cap : Pos := ⟨(1/64:ℝ)^δ⁻¹,Real.rpow_pos_of_pos (by norm_num) _⟩
  refine ⟨cap,?_⟩
  intro h d₀ b hp small width room
  have shrink := Real.rpow_le_rpow hp.le small δp.le
  have eq : (cap:ℝ)^δ=1/64 := by
    change ((1/64:ℝ)^δ⁻¹)^δ=1/64
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤1/64),inv_mul_cancel₀ δp.ne',Real.rpow_one]
  have cut : h^δ≤1/64 := shrink.trans_eq eq
  have split : h^(E/2-par.β)=h^δ*h^(E/2-E/640) := by
    rw [←Real.rpow_add hp]
    congr 1
    dsimp only [δ]
    ring
  calc
    (d₀:ℝ)/h^par.β ≤ (2*h^(E/2))/h^par.β :=
      div_le_div_of_nonneg_right width (Real.rpow_nonneg hp.le _)
    _ = 2*h^(E/2-par.β) := by rw [Real.rpow_sub hp,mul_div_assoc]
    _ = (2*h^δ)*h^(E/2-E/640) := by rw [split]; ring
    _ ≤ (33/1024:ℝ)*h^(E/2-E/640) :=
      mul_le_mul_of_nonneg_right (by linarith only [cut]) (Real.rpow_nonneg hp.le _)
    _ = (b:ℝ)/8 := by rw [room]; change _=33*h^(E/2-E/640)/128/8; ring

#print axioms native_history_wide_clearance

#print axioms history_fine_native_tape_gates

#print axioms historyFineMask
#print axioms history_fine_masks

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
