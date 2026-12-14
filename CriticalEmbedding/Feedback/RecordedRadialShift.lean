import CriticalEmbedding.Feedback.RadialShiftPrice
import CriticalEmbedding.Feedback.FourthBufferGain
import CriticalEmbedding.Feedback.RecordedPositionJets
import CriticalEmbedding.Feedback.MaterialExecutedWidth

/-!
# The physical divided shift on a recorded material flight

A single bound fixed before the initial installation pays all low rows.
A stage allowance puts the original material flight inside the buffer.
The recorded fourth position derivative pays the high rows at the full
smoothing width, using a separate factor of the width on the kernel.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

private theorem radial_shift_threshold {K ε target : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (ht : 0 < target) :
    0 < fixedSourceThreshold K ε target ∧
      ∀ x : ℝ, 0 < x → x ≤ fixedSourceThreshold K ε target → x^ε*K ≤ target := by
  have price := fixedSourceThreshold_spec hK hε ht
  refine ⟨price.1,?_⟩
  intro x hx paid
  simpa only [one_mul,pow_one] using
    price.2.2 x 1 hx paid zero_lt_one le_rfl 1 le_rfl K hK le_rfl

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2300] radialShiftLinearSeminorm radialShiftSecondSeminorm

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {u : ℝ // 0 < u}

/-- Every positive stage has an executed incoming edge, including a
repeat at that very stage. Its actual predecessor controls the width. -/
private theorem recorded_radial_width
    {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
    {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
    {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
    {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}
    {start p : PhysicalIterationState (n:=n) (M:=M)}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record start r p)
    (positive : 0 < r) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (exp : (blocks.block r).ε = blockExponent r/2048) :
    let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)/128
    0 < d ∧ d ≤ p.amplitude^(blockExponent r/640) * (p.width*p.amplitude^(blocks.block r).ε) := by
  have parent : ∃ t q, PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ t q p ∧ (r = t ∨ r = t+1) := by
    cases trace with
    | initial => exact (Nat.lt_irrefl _ positive).elim
    | @step _ q _ _ edge _ => exact ⟨_,q,edge,Or.inl rfl⟩
    | @exit t q _ _ edge _ _ _ => exact ⟨t,q,edge,Or.inr rfl⟩
  obtain ⟨t,q,edge,index⟩ := parent
  have bound := edge.executed_radial_width index (fine t) exp
  exact ⟨bound.1,bound.2.1⟩

/-- Use half of the exponent gap to cover the full flight, including
points outside the inner patch. -/
private theorem full_flight_margin {a e d b K : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (positive : 0 < d/128) (gap : d/128 ≤ a^(e/640)*b)
    (paid : a^(e/1280)*max 128 K ≤ 1) :
    0 < d ∧ d ≤ a^(e/1280)*b ∧ a^(e/1280)*K ≤ 1 := by
  have nonneg := Real.rpow_nonneg ha.le (e/1280)
  have factor := (mul_le_mul_of_nonneg_left (le_max_left _ _) nonneg).trans paid
  have split : a^(e/640) = a^(e/1280)*a^(e/1280) := by
    rw [← Real.rpow_add ha]
    exact congrArg (fun v : ℝ ↦ a^v) (by ring)
  refine ⟨by linarith only [positive],?_,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) nonneg).trans paid⟩
  calc
    d ≤ (a^(e/640)*b)*128 := (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mp gap
    _ = (a^(e/1280)*b)*(a^(e/1280)*128) := by rw [split]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg nonneg hb.le) factor

/-- Read the shift in the same divided chart units as the old and new
rows. Positive orders leave one whole factor of the observing width. -/
theorem material_divided_increment (f fbar : Model → Target) (z : Model)
    (sf : ContDiffAt ℝ ∞ f z) (sb : ContDiffAt ℝ ∞ fbar z)
    {μ d V : ℝ} {k : ℕ}
    (paid : d^(k-1) * ‖iteratedFDeriv ℝ k
        (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f))) z‖ ≤ V) :
    let old := μ⁻¹ • iteratedFDeriv ℝ (k+2) f z
    let current := μ⁻¹ • iteratedFDeriv ℝ (k+2) fbar z
    ∀ v : ℝ, 0 < v → v ≤ d →
      v^(k-1)*‖current-old‖ ≤ V ∧
        ∀ P : ℝ, v^k*‖old‖ ≤ P → v^k*‖current‖ ≤ P + (if k = 0 then V else v*V) := by
  intro old current v positive fit
  have identity : iteratedFDeriv ℝ (k+2) (μ⁻¹ • (fbar-f)) z = current-old := by
    dsimp only [current,old]
    have regular : ContDiffAt ℝ (k+2 : ℕ) (fbar-f) z := (sb.sub sf).of_le (by simp)
    rw [iteratedFDeriv_const_smul_apply regular,
      iteratedFDeriv_sub_apply (sb.of_le (by simp)) (sf.of_le (by simp)),smul_sub]
  change d^(k-1)*‖iteratedFDeriv ℝ k
    (fderiv ℝ (fderiv ℝ (μ⁻¹ • (fbar-f)))) z‖ ≤ V at paid
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,identity] at paid
  have close : v^(k-1)*‖current-old‖ ≤ V :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ positive.le fit _) (norm_nonneg _)).trans paid
  refine ⟨close,?_⟩
  intro P prior
  have extra : v^k*‖current-old‖ ≤ (if k = 0 then V else v*V) := by
    by_cases kz : k = 0
    · rw [if_pos kz]
      simpa only [kz,Nat.zero_sub] using close
    rw [if_neg kz]
    have edge : v^k = v*v^(k-1) := by
      calc
        _ = v^(k-1+1) := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero kz)]
        _ = _ := pow_succ' v _
    rw [edge,mul_assoc]
    exact mul_le_mul_of_nonneg_left close positive.le
  have tri : ‖current‖ ≤ ‖old‖ + ‖current-old‖ := by
    have bound := norm_add_le (current-old) old
    rw [sub_add_cancel,add_comm ‖current-old‖ ‖old‖] at bound
    exact bound
  apply (mul_le_mul_of_nonneg_left tri (pow_nonneg positive.le k)).trans
  rw [mul_add]
  exact add_le_add prior extra

private theorem material_centered_smooth
    (ag : BufferedScalarAtlas idx n M) (c : idx → Model) (s : Pos)
    (F : M → Target) (smooth : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ F)
    (i : idx) (z : Model) (hz : z ∈ ag.observationSet c s i) :
    ContDiffAt ℝ ∞ (nativePosition (F ∘ ((ag.chart i).symm : Model → M)) (c i) s) z := by
  have centered : nativePosition (F ∘ ((ag.chart i).symm : Model → M)) (c i) s =
      nativeReferenceMap ag c s F i - fun _ ↦ (s:ℝ)⁻¹ • F ((ag.chart i).symm (c i)) := by
    funext y
    exact smul_sub (s:ℝ)⁻¹ _ _
  rw [centered]
  exact (nativeReferenceMap_smooth ag c s F smooth i z hz).sub contDiffAt_const

private theorem full_width_high_row {b K B target : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (cost : b*K ≤ 1) (small : B ≤ target)
    (u v : Model → Target) (z : Model)
    (same : iteratedFDeriv ℝ (k+2) u z = iteratedFDeriv ℝ (k+2) v z)
    (high : b^(k-1)*‖iteratedFDeriv ℝ (k+2) v z‖ ≤ b*K*B) :
    b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) z‖ ≤ target := by
  change b^(k-1)*‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ u)) z‖ ≤ _
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv,same]
  exact high.trans ((mul_le_of_le_one_left hB cost).trans small)

/-- The bound is on the normalized difference of the actual smoothed
native position and its reference, for the original metric demand. -/
theorem exists_recorded_radial_shift (ag : BufferedScalarAtlas idx n M)
    (ρ : ℝ) (hρ : 0 < ρ) (target : ℝ) (ht : 0 < target) :
    ∃ initial : ℝ, 0 < initial ∧ ∀ r N : ℕ, ∃ cap : ℝ, 0 < cap ∧
    ∀ (blocks : PhysicalTransferBlocks ag) (comparison velocity : ℕ → ℝ≥0),
    QuarticBlockPrices blocks comparison velocity →
    ∀ (c : idx → Model) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (g : Reference.Draft.Metric n M) (Fstar : M → Target) (μ : ℝ), 0 < μ →
    ∀ β analytic : ℕ → ℝ, (∀ t, 2*β t ≤ blockExponent t/4096) →
    ∀ (h : ℝ) (hp : 0 < h) (small : h < 1), h ≤ initial →
    ∀ (record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
        PhysicalIterationState (n:=n) (M:=M) → Prop)
      (p : PhysicalIterationState (n:=n) (M:=M)), 0 < r →
    (finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p → p.amplitude ≤ cap →
    let b := p.width*p.amplitude^(blocks.block r).ε
    let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
    let demand := originalTransferDemand g (installedPosition Fstar p.position ((s:ℝ)*μ))
      ((s:ℝ)*μ) p.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let pair := smoothedCorrectionPair (blocks.block r).grade b
      native.part native.chart native.cutoff p.position demand
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    d ≤ b ∧ b ≤ 1 ∧ ∀ i : idx,
    let f := nativePosition (Fstar ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let fbar := nativePosition (Fbar ∘ ((ag.chart i).symm : Model → M)) (c i) s
    let u := μ⁻¹ • (fbar - f)
    ∀ z ∈ ag.observationSet c s i,
      (‖fderiv ℝ u z‖ ≤ target ∧ ‖ShapeResponse.rawHessian u z‖ ≤ target ∧
        ‖fderiv ℝ (ShapeResponse.rawHessian u) z‖ ≤ target) ∧
      ∀ k ≤ N, b^(k-1) * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) z‖ ≤ target ∧
        (ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ Fstar →
        let old := μ⁻¹ • iteratedFDeriv ℝ (k+2) f z
        let current := μ⁻¹ • iteratedFDeriv ℝ (k+2) fbar z
        ∀ v : ℝ, 0 < v → v ≤ b → v^(k-1)*‖current-old‖ ≤ target ∧
          ∀ P : ℝ, v^k*‖old‖ ≤ P →
            v^k*‖current‖ ≤ P + (if k = 0 then target else v*target)) := by
  obtain ⟨C,hC,byOrder⟩ := exists_radial_shift_price ag
  have nonneg := zero_le_one.trans hC
  have start := radial_shift_threshold (mul_nonneg nonneg (div_nonneg hρ.le (by norm_num : (0:ℝ) ≤ 4)))
    (by norm_num : (0:ℝ) < 1/16) ht
  refine ⟨_,start.1,?_⟩
  intro r N
  obtain ⟨K,hK,read⟩ := byOrder (Checks.outputGrade (blockExponent r)) N
  have width := coupledMomentWidth_spec ag.radius_pos
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 2048))
  have rate := div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 1280)
  have kernel := radial_shift_threshold (hK.trans (le_max_right 128 K)) rate zero_lt_one
  obtain ⟨L,hL,high⟩ := ag.exists_fourth_buffer_price (V:=Target)
    (Checks.outputGrade (blockExponent r)) N
  have highGate := radial_shift_threshold hL
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 2048)) zero_lt_one
  refine ⟨_,lt_min width.1 (lt_min kernel.1 highGate.1),?_⟩
  intro blocks comparison velocity prices c s hs g Fstar μ hμ β analytic fine h hp small paid
    record p positive trace admitted b d demand native pair Fbar
  have low := (recorded_low_gain trace (fun t ↦ (prices t).1) fine).1
  let B := h^(1/16:ℝ)*(ρ/4)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hp.le _) (div_nonneg hρ.le (by norm_num))
  have budget : C*B ≤ target := by
    dsimp only [B]
    rw [mul_left_comm]
    exact start.2 h hp paid
  have tiny : B ≤ target := (le_mul_of_one_le_left hB hC).trans budget
  have limit : C * ‖p.low ag c s‖ ≤ target := (mul_le_mul_of_nonneg_left low nonneg).trans budget
  have room := width.2.2 p.amplitude p.width p.positive
    (admitted.trans (min_le_left _ _)) p.width_pos p.width_le_one
  rw [← (prices r).2.1] at room
  have gap := recorded_radial_width trace positive fine (prices r).2.1
  have discount := Real.rpow_le_one p.positive.le p.small.le rate.le
  have later := admitted.trans (min_le_right _ _)
  have covers := kernel.2 p.amplitude p.positive (later.trans (min_le_left _ _))
  have fullCost : b*L ≤ 1 := by
    have priced := highGate.2 p.amplitude p.positive (later.trans (min_le_right _ _))
    rw [← (prices r).2.1] at priced
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one) hL).trans priced
  have full : 0 < d ∧ d ≤ p.amplitude^(blockExponent r/1280)*b ∧
      p.amplitude^(blockExponent r/1280)*K ≤ 1 :=
    full_flight_margin (e:=blockExponent r) p.positive room.1 gap.1 gap.2 covers
  refine ⟨full.2.1.trans (mul_le_of_le_one_left room.1.le discount),room.2.1,?_⟩
  intro i f fbar u z hz
  rw [← (prices r).1] at read high
  have measured := read c s hs b d (p.amplitude^(blockExponent r/1280)) μ room.1 room.2.1
    room.2.2 full.1 (Real.rpow_nonneg p.positive.le _) discount full.2.1 full.2.2 hμ
    Fstar p.position p.smooth demand i z hz
  have same : (smoothedCorrectionPair (blocks.block r).grade ((s:ℝ)*b)
      ag.part ag.chart ag.cutoff p.position demand).1 = pair.1 :=
    (ag.smoothMap_eq_physical c s (blocks.block r).grade room.1 p.position).symm
  rw [same] at measured
  refine ⟨⟨measured.1.1.trans limit,measured.1.2.1.trans limit,measured.1.2.2.trans limit⟩,?_⟩
  intro k hk
  have bound : b^(k-1) * ‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) z‖ ≤ target := by
    by_cases lower : k ≤ 1
    · have bare : d^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) z‖ ≤ target :=
        (measured.2 k hk).trans limit
      simpa only [Nat.sub_eq_zero_of_le lower,pow_zero,one_mul] using bare
    have real := high c s hs b room.1 room.2.1 room.2.2 p.position p.smooth B hB
      (fun a j hj w hw ↦ (recorded_position_jets trace (fun t ↦ (prices t).1) fine a w hw
        j (by omega)).le) i z hz k (by omega) hk
    have jets := divided_smoothed_jet ag c s (blocks.block r).grade room.1 hμ Fstar
      p.position p.smooth demand i z hz (k+2) (by omega)
    rw [same] at jets
    exact full_width_high_row (k:=k) hB fullCost tiny u
      (ag.smoothMap c s (blocks.block r).grade b p.position ∘ (ag.nativeCharts c s i).symm)
      z jets real
  refine ⟨bound,?_⟩
  intro smooth
  have smoothBar : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ Fbar :=
    smooth.add (contMDiff_const_rescale _
      (ag.smoothMap_contMDiff c s (blocks.block r).grade b p.smooth) ((s:ℝ)*μ))
  exact material_divided_increment f fbar z
    (material_centered_smooth ag c s Fstar smooth i z hz)
    (material_centered_smooth ag c s Fbar smoothBar i z hz) (μ:=μ) bound

#print axioms material_divided_increment
#print axioms exists_recorded_radial_shift
end CriticalEmbedding.Convergence
end
