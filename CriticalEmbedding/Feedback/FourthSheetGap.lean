import CriticalEmbedding.Feedback.FreshCenterOutside
import CriticalEmbedding.Feedback.FreshCenterFlight

/-! Actual scalar costs of the signed finite sheet sum, before the common
halo is pulled back. The baseline and the variation are both in physical
units. In the latter the same support, law and common offset are required;
the second term is subtracted before any absolute value or operator bound. -/
noncomputable section
open Set Filter Function
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {t : ℝ // 0 < t}

section Aggregate
variable {J r N : ℕ} {O : Set (CriticalEmbedding.E n)} {w : Pos}
    {gain band price ratio B : ℝ}

private theorem measured_sheet_sum
    (op : IsOpen O) (count : r ≤ N) (gp : 0 < gain)
    (bn : 0 ≤ band) (pn : 0 ≤ price) (rn : 0 ≤ ratio) (nn : 0 ≤ B)
    (f : Fin r → X → ℝ)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (f j) O)
    (jet : ∀ j, ∀ x ∈ O, ∀ k ≤ J, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (f j) x‖ ≤
          band * ratio * (price * (B/gain))) :
    ForcingJet J w O O (fun x ↦ gain * ∑ j, f j x)
      ((N * band * price)*ratio*B) := by
  have each (j : Fin r) (_ : j ∈ (Finset.univ : Finset (Fin r))) :
      ForcingJet J w O O (f j) (band * ratio * (price * (B/gain))) :=
    ⟨smooth j,(smooth j).of_le (by simp : (J : ℕ∞ω) ≤ ∞),by positivity,fun k hk x hx ↦ jet j x hx k hk⟩
  have total := ForcingJet.scale op Subset.rfl gain
    (ForcingJet.sum op Subset.rfl Finset.univ f (fun _ ↦ band * ratio * (price * (B/gain))) each)
  rw [abs_of_pos gp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change ForcingJet J w O O (gain • fun x ↦ ∑ j, f j x) _
  apply total.increase
  calc
    _ = (r * band * price)*ratio*B := by field_simp <;> ring
    _ ≤ _ := by gcongr

/-- Initial state. The finite angular table is independent of the varying
state. The price p is for a single signed, already normalized intensity.
The input bound 2*gain is precisely the radius used by halo_short_schedule. -/
theorem measured_sheet_start
    (op : IsOpen O) (count : r ≤ N) (gp : 0 < gain)
    (bn : 0 ≤ band) (pn : 0 ≤ price) (rn : 0 ≤ ratio)
    (V V₀ : Fin r → X → ℝ)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (V j) O)
    (origin : ∀ j, ContDiffOn ℝ ∞ (V₀ j) O)
    (jet : ∀ j, ∀ x ∈ O, ∀ k ≤ J, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (V j - V₀ j) x‖ ≤
        band * ratio * price) :
    ForcingJet J w O O (fun x ↦ gain * ((∑ j, V j x) - ∑ j, V₀ j x))
      ((N * band * price)*ratio*(2*gain)) := by
  have debit (j : Fin r) (x : X) (hx : x ∈ O) (k : ℕ) (hk : k ≤ J) :=
    jet j x hx k hk
  have full := measured_sheet_sum (B:=2*gain) (J:=J) (w:=w) op count gp bn pn rn (by positivity)
    (fun j ↦ V j - V₀ j) (fun j ↦ (smooth j).sub (origin j)) (by
      intro j x hx k hk
      refine (debit j x hx k hk).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg bn rn))
      rw [mul_div_cancel_right₀ _ gp.ne']
      linarith only [pn])
  simpa only [Pi.sub_apply,Finset.sum_sub_distrib] using full

/-- Difference. The measured signed flight D is evaluated with one and the
same center law as the two endpoint sheets. An identity on O suffices;
no global differentiability for the raw intensities is assumed here. -/
theorem measured_sheet_change
    (op : IsOpen O) (count : r ≤ N) (gp : 0 < gain)
    (bn : 0 ≤ band) (pn : 0 ≤ price) (rn : 0 ≤ ratio) (nn : 0 ≤ B)
    (V V₀ W W₀ «D» : Fin r → X → ℝ)
    (smooth : ∀ j, ContDiffOn ℝ ∞ (V j) O ∧ ContDiffOn ℝ ∞ (V₀ j) O ∧
                   ContDiffOn ℝ ∞ (W j) O ∧ ContDiffOn ℝ ∞ (W₀ j) O)
    (signed : ∀ j x, x ∈ O → «D» j x = (V j x - V₀ j x) - (W j x - W₀ j x))
    (jet : ∀ j, ∀ x ∈ O, ∀ k ≤ J, (w:ℝ)^k * ‖iteratedFDeriv ℝ k («D» j) x‖ ≤
        band * ratio * (price * (B/gain))) :
    ForcingJet J w O O ((fun x : CriticalEmbedding.E n ↦ gain * ((∑ j, V j x) - ∑ j, V₀ j x)) -
      fun x : CriticalEmbedding.E n ↦ gain * ((∑ j, W j x) - ∑ j, W₀ j x)) ((N * band * price)*ratio*B) := by
  have valid (j : Fin r) : ContDiffOn ℝ ∞ («D» j) O := by
    obtain ⟨v,v₀,w,w₀⟩ := smooth j
    exact ((v.sub v₀).sub (w.sub w₀)).congr (fun x hx ↦ signed j x hx)
  have full := measured_sheet_sum op count gp bn pn rn nn «D» valid jet
  apply full.congr op Subset.rfl
  intro x hx
  rw [Pi.sub_apply,← mul_sub]
  simp only [show ∀ j, «D» j x = (V j x - V₀ j x) - (W j x - W₀ j x) from fun j ↦ signed j x hx,Finset.sum_sub_distrib]

end Aggregate

open MeasureTheory Metric
variable {Z Θ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]
local notation "FlightSpace" => (((ℝ × (X × Z)) × X) × X)

/-- Actual packed sheets, one receiver per sheet and a common angle law.
The second state is read on the same radial table; the two prices use a
single multiplication by gain on the physical sum. -/
theorem original_flight_price {l num : ℕ} {V : Fin l → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (J : ℕ) (count : l ≤ num) (O : Set X) (op : IsOpen O)
    (w : Pos) (d b : ℝ) (dn : 0 ≤ d) (dw : d ≤ w) (bp : 0 < b)
    (o : X) (P : ∀ j, Set (V j)) (ν : Measure Θ) [IsFiniteMeasure ν] (point : ∀ j, Θ → V j)
    (pt : ∀ j, Continuous (point j)) (marked : ∀ j θ, point j θ ∈ P j)
    (a : X → ℝ) (mask : tsupport a ⊆ closedBall o (4*b))
    (gain price c A : ℝ) (gp : 0 < gain) (pn : 0 ≤ price) (cp : 0 < c) (an : 0 ≤ A)
    (E E₀ : ∀ j, (((ℝ × (X × V j)) × X) × X) → ℝ)
    (plateau : ∀ j, ∀ z : X × V j, z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) →
      (w:ℝ)⁻¹ • z.2 ∈ P j → ∀ (h:ℝ) (x Y:X), E j =ᶠ[𝓝 (((h,z),x),Y)] E₀ j)
    (regular : ∀ j, ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X × V j, ∀ Y : X,
      ContDiffAt ℝ ∞ (E j) (((h,p),x),Y))
    (joint : ∀ j, ∀ x ∈ O, ∀ p : X × V j, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X × V j, ∀ Y : X, ∀ i ≤ J+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom (E j) w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let law := (volume : Measure X).prod ν
    let value := fun (f : Fin l → X → ℝ) (h : ℝ) (j : Fin l) (x : X) =>
      ∫ p, freshCenterFlight (E₀ j) w w (point j) a (f j) h p x ∂law
    let u := d / (w:ℝ)
    let response := fun f x ↦ gain * ((∑ j, value f u j x) - ∑ j, value f 0 j x)
    let A₁ := A*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^J * A₁ * Real.exp (1+1/(2*c₁)) *
      (∫ Y : X, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    let valid := fun f ↦ (∀ j, ContDiffOn ℝ ∞ (value f u j) O ∧
                                  ContDiffOn ℝ ∞ (value f 0 j) O) ∧
                         ∀ j, ForcingJet (J+1) w univ univ (fun y ↦ a y^2*f j y) price
    let C := (num:ℝ)*band*price
    ∀ f, valid f → ForcingJet J w O O (response f) (C*u*(2*gain)) ∧
      ∀ g, valid g → ∀ B ≥ 0,
        (∀ j, ForcingJet (J+1) w univ univ (fun y ↦ a y^2*(f j y-g j y)) (price*(B/gain))) →
        ForcingJet J w O O (response f - response g) (C*u*B) := by
  intro law value u response A₁ c₁ band valid C f vf
  have small : 0 < 32*b := by positivity
  have support : tsupport a ⊆ closedBall o (32*b/8) := by rwa [show 32*b/8=4*b by ring]
  have bn : 0 ≤ band := by
    have pos : 0 ≤ ∫ Y : X, Real.exp (-(c₁/2)*‖Y‖^2) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    unfold band A₁
    positivity
  have ui : u ∈ Icc (0:ℝ) 1 := ⟨div_nonneg dn w.property.le,(div_le_one w.property).mpr dw⟩
  have pay (F : Fin l → X → ℝ) (j : Fin l) (R : ℝ)
      (jet : ForcingJet (J+1) w univ univ (fun y ↦ a y^2*F j y) R) :
      ∀ x ∈ O, ∀ k ≤ J, (w:ℝ)^k * ‖iteratedFDeriv ℝ k (value F u j-value F 0 j) x‖ ≤ band*u*R :=
    fresh_center_masked_turn w a (F j) jet cp an le_rfl dn dw O op ν (point j) (pt j) small
      w.property (marked j) support (E j) (E₀ j) (plateau j) (regular j) (joint j)
  constructor
  · exact measured_sheet_start op count gp bn pn ui.1 (value f u) (value f 0)
      (fun j ↦ (vf.1 j).1) (fun j ↦ (vf.1 j).2) (fun j ↦ pay f j price (vf.2 j))
  intro g vg B b0 dx
  let dg := fun j ↦ value (f-g) u j - value (f-g) 0 j
  refine measured_sheet_change op count gp bn pn ui.1 b0 (value f u) (value f 0)
    (value g u) (value g 0) dg (fun j ↦ ⟨(vf.1 j).1,(vf.1 j).2,vg.1 j⟩) ?_
    (fun j ↦ pay (f-g) j _ (dx j))
  intro j x hx
  have atTime (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
      value (f-g) h j x = value f h j x - value g h j x := by
    have pointwise (p : X × V j) (Y : X) :
        ‖E j (((h,p),x),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2) := by
      simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
        joint j x hx p h hh 0 Y 0 (Nat.zero_le _)
    exact fresh_center_masked_sub (b:=(w:ℝ)) (a:=a) (f:=f j) (g:=g j) small
      w.property (pt j) (marked j) ν (contDiffOn_univ.mp (vf.2 j).smooth).continuous
      (contDiffOn_univ.mp (vg.2 j).smooth).continuous support (plateau j) an cp
      (regular j x hx h hh) pointwise
  change value (f-g) u j x - value (f-g) 0 j x = _
  rw [atTime u ui,atTime 0 ⟨le_rfl,zero_le_one⟩]
  ring


/-- One quote covers every retained derivative and every occurrence of the
same radial family. Neither the full number of occurrences in the late
partition nor its law enters the quote. Positive-width smoothness is
obtained on the open collar; only the original zero slot needs its own
sharp identification with the primary angular column. -/
theorem uniform_original_flight (num J : ℕ) (c A price mass : ℝ)
    (cp : 0 < c) (an : 0 ≤ A) (pn : 0 ≤ price) (mn : 0 ≤ mass) :
    ∃ C ≥ (0:ℝ), ∀ k ≤ J, ∀ {l : ℕ} (count : l ≤ num)
      {V : Fin l → Type*} {Θ : Type*} [∀ j, NormedAddCommGroup (V j)]
      [∀ j, NormedSpace ℝ (V j)] [∀ j, FiniteDimensional ℝ (V j)]
      [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
      (O : Set X), IsOpen O → ∀ (w : Pos) (d b : ℝ), 0 < d → d ≤ w → 0 < b →
      ∀ (o : X) (P : ∀ j, Set (V j)) (ν : Measure Θ) [IsFiniteMeasure ν] (point : ∀ j, Θ → V j),
        ν.real univ ≤ mass → (∀ j, Continuous (point j)) → (∀ j θ, point j θ ∈ P j) →
      ∀ (a : X → ℝ), tsupport a ⊆ closedBall o (4*b) → ∀ gain : ℝ, 0 < gain →
      ∀ E E₀ : ∀ j, (((ℝ × (X × V j)) × X) × X) → ℝ,
      (∀ j, ∀ z : X × V j, z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) →
        (w:ℝ)⁻¹ • z.2 ∈ P j → ∀ (h:ℝ) (x Y:X), E j =ᶠ[𝓝 (((h,z),x),Y)] E₀ j) →
      (∀ j, ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X × V j, ∀ Y : X,
        ContDiffAt ℝ ∞ (E j) (((h,p),x),Y)) →
      (∀ j, ∀ x ∈ O, ∀ p : X × V j, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X × V j, ∀ Y : X, ∀ i ≤ J+1,
        ‖iteratedFDeriv ℝ i (freshCenterZoom (E j) w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) →
    let law := (volume : Measure X).prod ν
    let value := fun (f : Fin l → X → ℝ) (h : ℝ) (j : Fin l) (x : X) =>
      ∫ p, freshCenterFlight (E₀ j) w w (point j) a (f j) h p x ∂law
    let u := d / (w:ℝ)
    let response := fun f x ↦ gain * ((∑ j, value f u j x) - ∑ j, value f 0 j x)
    let accepts := fun f ↦ (∀ j, ContDiffOn ℝ ∞ (value f 0 j) O) ∧
      ∀ j, ForcingJet (k+1) w univ univ (fun y ↦ a y^2*f j y) price
    ∀ f, accepts f → (∀ j, ContDiffOn ℝ ∞ (value f u j) O) ∧
      ForcingJet k w O O (response f) (C*u*(2*gain)) ∧
      ∀ g, accepts g → ∀ B ≥ 0,
        (∀ j, ForcingJet (k+1) w univ univ (fun y ↦ a y^2*(f j y-g j y)) (price*(B/gain))) →
        ForcingJet k w O O (response f - response g) (C*u*B) := by
  let A₁ := A*Real.exp (1+1/(2*c))
  let c₁ := c/2
  let integral := ∫ Y : X, Real.exp (-(c₁/2)*‖Y‖^2)
  have ip : 0 ≤ integral := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have ap : 0 ≤ A₁ := mul_nonneg an (Real.exp_pos _).le
  let bill := fun (i : ℕ) (q : ℝ) ↦
    (num:ℝ) * ((2:ℝ)^i * A₁ * Real.exp (1+1/(2*c₁)) * integral * q) * price
  refine ⟨bill J mass,by unfold bill; positivity,?_⟩
  intro k hk l count V Θ nZ vZ fZ mT cT msT bT O op w d b dp dw bp o P ν finite point below
    pt marked a mask gain gp E E₀ plateau regular joint law value u response accepts f vf
  have cap : bill k (ν.real univ) ≤ bill J mass := by
    unfold bill
    gcongr
    all_goals first | norm_num | assumption
  have up : 0 < u := div_pos dp w.property
  have ui : u ∈ Icc (0:ℝ) 1 := ⟨up.le,(div_le_one w.property).mpr dw⟩
  have pos : 0 < 32*b := by positivity
  have cut : tsupport a ⊆ closedBall o (32*b/8) := by rwa [show 32*b/8=4*b by ring]
  have smooth {g : Fin l → X → ℝ} (ok : accepts g) (j : Fin l) :
      ContDiffOn ℝ ∞ (value g u j) O := by
    apply fresh_open_masked (w:=w) pos u up O op a (g j) (contDiffOn_univ.mp (ok.2 j).smooth)
      cut ν (point j) (pt j) (P j) (marked j) (E j) (E₀ j) (plateau j)
      (fun x hx ↦ regular j x hx u ui) an cp
    intro x hx p Y
    simpa only [norm_iteratedFDeriv_zero,freshCenterZoom,smul_zero,add_zero] using
      joint j x hx p u ui 0 Y 0 (Nat.zero_le _)
  obtain ⟨start,changeFee⟩ := original_flight_price k count O op w d b dp.le dw bp o P ν point pt
    marked a mask gain price c A gp pn cp an E E₀ plateau regular
    (fun j x hx p h hh z Y i hi ↦ joint j x hx p h hh z Y i (hi.trans (Nat.succ_le_succ hk)))
    f ⟨fun j ↦ ⟨smooth vf j,vf.1 j⟩,vf.2⟩
  have base := mul_le_mul_of_nonneg_right cap up.le
  refine ⟨smooth vf,start.increase (mul_le_mul_of_nonneg_right base (by positivity)),?_⟩
  intro g vg B bn changes
  exact (changeFee g ⟨fun j ↦ ⟨smooth vg j,vg.1 j⟩,vg.2⟩ B bn changes).increase
    (mul_le_mul_of_nonneg_right base bn)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
