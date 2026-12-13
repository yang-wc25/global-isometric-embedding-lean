import CriticalEmbedding.Installation.TerminalShapeSamplingEstimates
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.Installation.GroupedTerminalMarkAtlas
import CriticalEmbedding.Coefficients.NativeSmoothedMaterialRows
import CriticalEmbedding.Coefficients.NativeMeasuredShapeInputs
import CriticalEmbedding.Coefficients.NativeFundedLowShapeColumns
import CriticalEmbedding.Coefficients.NativeFourPartStressModel
import CriticalEmbedding.Convergence.PhysicalTerminalSourceBuffers
import CriticalEmbedding.Convergence.PhysicalInstalledJetBalance
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Endpoint.TerminalShapeCoordinates
import GlobalEmbedding.Paper.FinitePositiveSpanStability
import Mathlib.Data.Set.Sigma
import Upgrade.RankQSchurRank

/-! Physical displacement estimates and sampling on the chosen low-class book. -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation CriticalEmbedding.Installation.FirstJetClass
open CriticalEmbedding.Installation.PolarGap CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Installation.TerminalMetricBudget.InstalledPacket
open CriticalEmbedding.Installation.TerminalShapeBudget
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical ContDiff Topology BigOperators NNReal

namespace CriticalEmbedding.Installation.TerminalSampledShape

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n q : ℕ}

variable {S : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

section Physical

private local instance physicalFirstNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance physicalFirstSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance
private local instance physicalHessNorm :
    NormedAddCommGroup (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance physicalHessSpace :
    NormedSpace ℝ (Eu n →L[ℝ] Eu n →L[ℝ] Eu (criticalDim n)) := inferInstance

variable {«ι» M : Type*} [Fintype «ι»] [TopologicalSpace M]
  [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,Eu n) ∞ M]
local notation "X" => Eu n
local notation "Y" => Eu (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

private theorem native_raw_stage_width_cap
    {A : BufferedScalarAtlas «ι» n M} {c : «ι» → X} {s : {v : ℝ // 0<v}} {hs : (s:ℝ)≤1}
    {B : ℕ → TransferBlock} {metric : CriticalEmbedding.Reference.Draft.Metric n M}
    {Fstar : M→Y} {σ : ℝ} (r : ℕ) (mult K η : ℝ) (hm : 0<mult) (hK : 0≤K) (hη : 0<η) :
    let cap := fixedSourceThreshold (mult*(1+K)) (physicalFeedbackMargin r) (min 1 η)
    0<cap ∧ cap<1 ∧ ∀ (p : PhysicalIterationState (n:=n) (M:=M)),
      PhysicalIterationStandard A c s hs B metric Fstar σ r p → (B r).ε=blockExponent r/2048 →
      p.amplitude≤cap → ∀ x : ℝ,blockExponent r≤x →
      let h := p.amplitude
      let β := p.width*h^(B r).ε
      let ell := Real.sqrt (h^x)
      let d := mult*ell
      0<d ∧ d≤β ∧ (1+K)*(d/β)≤min 1 η := by
  intro cap
  have hk : 0≤mult*(1+K) := mul_nonneg hm.le (by linarith)
  obtain ⟨pos,one,buy⟩ := fixedSourceThreshold_spec hk (physicalFeedbackMargin_pos r) (lt_min zero_lt_one hη)
  refine ⟨pos,one,?_⟩
  intro p std exp small x hx h β ell d
  have hh : 0<h := p.positive
  have hb : 0<β := mul_pos p.width_pos (Real.rpow_pos_of_pos hh _)
  have he : 0<ell := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hd : 0<d := mul_pos hm he
  have hβ : β=h^(p.incomingExponent+(B r).ε) := (Real.rpow_add hh _ _).symm
  have hroot : ell=h^(x/2) := by
    change Real.sqrt (h^x)=_
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have ratio : ell/β≤h^(physicalFeedbackMargin r) := by
    rw [hroot,hβ,←Real.rpow_sub hh]
    exact Real.rpow_le_rpow_of_exponent_ge hh p.small.le (by linarith only [std.feedback_margin exp,hx])
  have load := buy h 1 hh small zero_lt_one le_rfl 1 le_rfl (mult*(1+K)) hk le_rfl
  have weighted : (1+K)*(d/β)≤min 1 η := calc
    _ = (mult*(1+K))*(ell/β) := by dsimp only [d]; ring
    _ ≤ (mult*(1+K))*h^(physicalFeedbackMargin r) := mul_le_mul_of_nonneg_left ratio hk
    _ ≤ _ := by
      rw [mul_comm (mult*(1+K))]
      simpa only [one_mul,pow_one] using load
  have ratioOne : d/β≤1 := (le_mul_of_one_le_left (div_nonneg hd.le hb.le) (by linarith : 1≤1+K)).trans
    (weighted.trans (min_le_left _ _))
  exact ⟨hd,(div_le_one hb).mp ratioOne,weighted⟩

#print axioms native_raw_stage_width_cap


/-- A single finite-order price for the actual placed mean, purchased after
that mean and before the observing width. -/
private theorem native_placed_mean_observation_prices
    (A : BufferedScalarAtlas «ι» n M) (center : «ι» → X) (scale : {r : ℝ // 0 < r})
    (Pglobal : Convergence.QuarticMeanField n M) (m : ℕ) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ δ : ℝ, 0 ≤ δ →
      let cap := max p (∑ j : Fin (m+3), δ^j.val * p)
      ∀ i z, z ∈ A.observationSet center scale i →
        let obs := A.nativeCharts center scale i
        Endpoint.meanObservationPrice (Pglobal.field ∘ (obs.symm : X → M)) z m δ ≤ cap ∧
        Convergence.NativePacketBound obs z (m+2) δ Pglobal.field cap := by
  classical
  let obs := A.nativeCharts center scale
  let body := A.observationSet center scale
  let fieldAt := fun i => Pglobal.field ∘ ((obs i).symm : X → M)
  have compact (i : «ι») : IsCompact (body i) :=
    nativeOuterCutoff_hasCompactSupport (A.compactCutoff i) (center i) scale
  have inside (i : «ι») : body i ⊆ (obs i).target :=
    nativeOuterCutoff_support_in_chart (A.supportCutoff i) (center i) scale
  have smoothAt (i : «ι») (z : X) (hz : z ∈ body i) : ContDiffAt ℝ ∞ (fieldAt i) z :=
    (Pglobal.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (center i) scale) (inside i hz))).contDiffAt
  obtain ⟨p,hp,jet⟩ := Convergence.exists_compact_coefficient_jet_price body compact fieldAt smoothAt 0 (m+3)
  refine ⟨p,hp,?_⟩
  intro δ hδ cap i z hz
  have point : ‖fieldAt i z‖ ≤ p := by
    simpa only [Nat.add_zero,norm_iteratedFDeriv_zero] using jet i 0 (Nat.zero_le _) z hz
  have fee : Endpoint.meanObservationPrice (fieldAt i) z m δ ≤ cap := by
    apply max_le_max point
    apply Finset.sum_le_sum
    intro l _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ _)
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Nat.add_zero] using jet i (l.val+1) (by have hl := l.isLt; omega) z hz
  have measured := Endpoint.nativePacketBound_meanObservation Pglobal (obs i) z (inside i hz) m δ hδ
  exact ⟨fee,measured.1.trans fee,fun k hk => (measured.2 k hk).trans fee⟩

#print axioms native_placed_mean_observation_prices

theorem sampled_displacement_all_orders (A : BufferedScalarAtlas «ι» n M)
    (t : ℝ) (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0 ≤ Hu ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ 1 →
      ∀ (μ b : ℝ), 0 < μ → 0 < b → b ≤ 1 → 2*b ≤ A.radius → ∀ (F W : M → Y)
      (hW : ContMDiff IM IY ∞ W), ‖A.lowPosition c s W hW‖ ≤ ρ →
      ∀ («D» : SymmetricTensorSection (I := IM) (M := M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s : ℝ)*b) A.part A.chart A.cutoff W «D»
      let Fbar := installedPosition F pair.1 ((s : ℝ)*μ)
      let f := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      let fbar := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
      let u := μ⁻¹ • (fbar-f)
      ∀ x ∈ A.observationSet c s i,
        (‖fderiv ℝ u x‖ ≤ t ∧ ‖ShapeResponse.rawHessian u x‖ ≤ t ∧ ‖fderiv ℝ (ShapeResponse.rawHessian u) x‖ ≤ t) ∧
        ∀ k ≤ N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖ ≤ Hu := by
  obtain ⟨ρ,hρ,hρ1,raw⟩ := A.exists_common_lowPosition_radius (F := Y) ht
  refine ⟨ρ,hρ,hρ1,?_⟩
  intro m N
  obtain ⟨C,hC,high⟩ := exists_smoothed_displacement_first_array_gain A m (N+1)
  refine ⟨max C t,hC.trans (le_max_left ..),?_⟩
  intro c s hs μ b hμ hb hb1 hbuf F W hW low «D» i pair Fbar f fbar u x hx
  let E := A.nativeCharts c s i
  let SW := A.smoothMap c s m b W
  let U := SW ∘ (E.symm : X → M)
  have smooth := A.smoothMap_contMDiff c s m b hW
  have reg : ContDiffAt ℝ ∞ U x := ((smooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s)
    (nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s hx))).contDiffAt
  have eq : pair.1 = SW := (A.smoothMap_eq_physical c s m hb W).symm
  have centered : u = U-fun _ ↦ U 0 := by
    change μ⁻¹ • (nativePosition (installedPosition F pair.1 ((s : ℝ)*μ) ∘ ((A.chart i).symm : X → M)) (c i) s -
      nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) = _
    rw [eq]
    funext y
    change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (E.symm y)+((s : ℝ)*μ) • SW (E.symm y))-
      (F ((A.chart i).symm (c i))+((s : ℝ)*μ) • SW ((A.chart i).symm (c i))))-
      (s : ℝ)⁻¹ • (F (E.symm y)-F ((A.chart i).symm (c i)))) = U y-U 0
    have origin : E.symm (0 : X) = (A.chart i).symm (c i) := by
      change (A.chart i).symm (c i+(s : ℝ) • (0:X)) = _
      rw [smul_zero,add_zero]
    change _ = SW (E.symm y)-SW (E.symm (0:X))
    rw [origin,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,smul_smul,smul_smul,
      mul_assoc,← mul_assoc (s:ℝ)⁻¹,inv_mul_cancel₀ s.property.ne',one_mul,
      inv_mul_cancel₀ hμ.ne',one_smul]
  have jets (j : ℕ) (hj : 1 ≤ j) : iteratedFDeriv ℝ j u x = iteratedFDeriv ℝ j U x := by
    have sj : ContDiffAt ℝ j U x := reg.of_le (by simp)
    rw [centered,iteratedFDeriv_sub_apply sj contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : j ≠ 0) (U 0),
      Pi.zero_apply,sub_zero]
  have li := (raw c s hs m b hb hbuf W hW low).2
  have lowTable := (A.lowPosition_norm_le_iff c s SW smooth ht.le).mp li.le
  have pay (j : ℕ) (hj : 1 ≤ j) (top : j ≤ 3) : ‖iteratedFDeriv ℝ j u x‖ ≤ t := by
    rw [jets j hj]
    exact lowTable i j top x hx
  have h₁ : ‖fderiv ℝ u x‖ ≤ t := by simpa only [norm_iteratedFDeriv_one] using pay 1 (by decide) (by decide)
  have bounds := ShapeResponse.raw_jet_norms u x
  have h₂ := bounds.1.le.trans (pay 2 (by decide) (by decide))
  have h₃ := bounds.2.le.trans (pay 3 (by decide) (by decide))
  refine ⟨⟨h₁,h₂,h₃⟩,?_⟩
  intro k hk
  cases k with
  | zero =>
    simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using h₂.trans (le_max_right C t)
  | succ l =>
    have gain := high c s hs b hb hb1 hbuf W hW (l+2) (by omega) (by omega) i x hx
    have H : ‖iteratedFDeriv ℝ (l+1) (ShapeResponse.rawHessian u) x‖ = ‖iteratedFDeriv ℝ (l+3) U x‖ := by
      simp only [ShapeResponse.rawHessian,norm_iteratedFDeriv_fderiv,jets (l+3) (by omega)]
    rw [H]
    have fee := (mul_le_mul_of_nonneg_left (low.trans hρ1) hC).trans_eq (mul_one C)
    simpa only [Nat.add_sub_cancel, Nat.succ_sub_one] using gain.trans (fee.trans (le_max_left C t))
-- This identity holds on the whole chart-coordinate type, so every
-- derivative field below is transported as a function, not at one point.
theorem native_centered_position_eq
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (i : «ι») :
    nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s =
      nativeReferenceMap A c s F i - fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) := by
  funext y
  exact smul_sub (s:ℝ)⁻¹ _ _

theorem native_divided_displacement_first_eq
    (f fbar : Eu n → Eu (criticalDim n)) (v vbar : Eu (criticalDim n)) (μ : ℝ) :
    fderiv ℝ (μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v))) =
      fderiv ℝ (μ⁻¹ • (fbar-f)) := by
  have centered : μ⁻¹ • ((fbar-fun _ => vbar)-(f-fun _ => v)) =
      fun y => (μ⁻¹ • (fbar-f)) y-μ⁻¹ • (vbar-v) := by
    funext y
    change μ⁻¹ • ((fbar y-vbar)-(f y-v))=μ⁻¹ • (fbar y-f y)-μ⁻¹ • (vbar-v)
    rw [←smul_sub]
    congr 1
    abel
  funext y
  rw [centered,fderiv_sub_const]

theorem native_reference_smooth_on_chart
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → Eu n) (s : {r : ℝ // 0<r})
    (F : M → Eu (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F)
    (i : «ι») (O : Set (Eu n)) (inside : O⊆(A.nativeCharts c s i).target) :
    ContDiffOn ℝ ∞ (nativeReferenceMap A c s F i) O := by
  intro y hy
  have coordinate := contMDiffAt_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) (inside hy)
  exact (((hF.contMDiffAt.comp y coordinate).contDiffAt).const_smul ((s:ℝ)⁻¹)).contDiffWithinAt

-- First select the row tolerance, then use the original smoothed
-- displacement theorem to buy its actual low-position radius. The
-- resulting radius precedes the state, its amplitude and its width.
-- R remains an honest early material price: its old-map/column entries
-- below must be paid by that same material, not by a later compactness choice.
private theorem native_actual_state_row_sampling_radius
    (A : BufferedScalarAtlas «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (B a R η : ℝ) (ha : 0<a) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1 ∧ ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)) (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O → fderiv ℝ f x∈firstJets B a →
      ‖ShapeResponse.rawHessian f x‖≤R → ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨δ,hd,_,_,rowPrice⟩ := native_comparison_row_sampling_radius
    (q:=q) j B a R η ha hη
  obtain ⟨ρ,hρ,hρOne,orderPrice⟩ := sampled_displacement_all_orders A δ hd
  refine ⟨ρ,hρ,hρOne,?_⟩
  intro m N
  obtain ⟨Hu,hHu,samplePrice⟩ := orderPrice m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF p low «D» i pair Fbar f fbar u O opened inside
    frame strength ν regular normal x hx xO first oldSecond oldThird cols old updated oldReg
  have hFbar : ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ Fbar :=
    physicalComparison_contMDiff A s μ m b F p.position hF p.smooth «D»
  have rf : ContDiffOn ℝ ∞ f O := native_reference_smooth_on_chart A c s F hF i O inside
  have rb : ContDiffOn ℝ ∞ fbar O := native_reference_smooth_on_chart A c s Fbar hFbar i O inside
  have ru : ContDiffOn ℝ ∞ u O := (rb.sub rf).const_smul μ⁻¹
  let f₀ := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let fb₀ := nativePosition (Fbar ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  let u₀ := μ⁻¹ • (fb₀-f₀)
  have oldCenter : f₀=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have newCenter : fb₀=fbar-fun _ => (s:ℝ)⁻¹ • Fbar ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s Fbar i
  have firstEq : fderiv ℝ u₀=fderiv ℝ u := by
    dsimp only [u₀]
    rw [oldCenter,newCenter]
    exact native_divided_displacement_first_eq f fbar _ _ μ
  have hessianEq : ShapeResponse.rawHessian u₀=ShapeResponse.rawHessian u := by
    unfold ShapeResponse.rawHessian
    rw [firstEq]
  have sampled := samplePrice c s hs μ b hμ hb hbOne hbuf F p.position p.smooth low «D» i x hx
  change (‖fderiv ℝ u₀ x‖≤δ ∧ ‖ShapeResponse.rawHessian u₀ x‖≤δ ∧
    ‖fderiv ℝ (ShapeResponse.rawHessian u₀) x‖≤δ) ∧
    (∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u₀) x‖≤Hu) at sampled
  rw [firstEq,hessianEq] at sampled
  refine ⟨?_,sampled.2⟩
  exact rowPrice f fbar μ hμ hμOne O opened (rf.of_le (by simp)) (ru.of_le (by simp))
    frame strength regular normal x xO first oldSecond oldThird
    sampled.1.1 sampled.1.2.1 sampled.1.2.2 cols oldReg

-- Consume the same low-class purchase already used by the installation.
-- Its constants are retained; the only new choice is a smaller positive
-- radius, still before all subsequent states, widths and references.
/-- The original low-class book and the actual terminal material prices
select one positive low radius before every smoothing and derivative order.
The same state and demand give the comparison class, the complete physical
row and its true first derivative, at every original observed point. -/
theorem exists_same_low_class_shape_sampling
    (g : CriticalEmbedding.Reference.Draft.Metric n M) (A : BufferedScalarAtlas «ι» n M)
    (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n))
    (L α ρ₀ R η : ℝ) (hα : 0<α) (hρ₀ : 0<ρ₀) (hρ₀One : ρ₀≤1)
    (book : UniformPhysicalComparisonLowJets g A (1/2) L α ρ₀)
    (oneR : 1≤R) (hη : 0<η) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤ρ₀ ∧ ρ≤1 ∧
      ∀ m N : ℕ, ∃ Hu : ℝ, 0≤Hu ∧
      ∀ (c : «ι» → Eu n) (s : {r : ℝ // 0<r}), (s:ℝ)≤1 →
      ∀ (μ b : ℝ), 0<μ → μ≤1 → 0<b → b≤1 → 2*b≤A.radius →
      ∀ (F : M → Eu (criticalDim n)),
      ContMDiff 𝓘(ℝ,Eu n) 𝓘(ℝ,Eu (criticalDim n)) ∞ F →
      (∀ x v,|originalResidual g F x v v|≤(1/2:ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c s (1/2) F →
      ∀ (p : PhysicalIterationState (n:=n) (M:=M)), ‖p.low A c s‖≤ρ →
      ∀ («D» : SymmetricTensorSection (I:=𝓘(ℝ,Eu n)) (M:=M)),
      PhysicalComparisonLowJets A c s m b μ L α F p.position «D» ∧
      ∀ (i : «ι»),
      let pair := smoothedCorrectionPair m ((s:ℝ)*b) A.part A.chart A.cutoff p.position «D»
      let Fbar := installedPosition F pair.1 ((s:ℝ)*μ)
      let f := nativeReferenceMap A c s F i
      let fbar := nativeReferenceMap A c s Fbar i
      let u := μ⁻¹ • (fbar-f)
      ∀ (O : Set (Eu n)), IsOpen O → O⊆(A.nativeCharts c s i).target →
      ∀ (frame : Eu n → Eu q →L[ℝ] Eu (criticalDim n))
        (strength : Eu n → Eu q →L[ℝ] Eu q),
      let ν := physicalShapeColumns frame strength
      (∀ k,ContDiffOn ℝ 1 (ν k) O) →
      (∀ k y,y∈O → ν k y∈firstJetNormal (fderiv ℝ f y)) →
      ∀ x∈A.observationSet c s i, x∈O →
      (∀ k,‖ν k x‖≤R ∧ ‖fderiv ℝ (ν k) x‖≤R) →
      let old := physicalMaterialShapeRow j μ f frame strength
      let updated := physicalMaterialShapeRow j μ fbar (carrierTransportedFrame f fbar frame) strength
      DifferentiableAt ℝ old x →
      (‖updated x-old x‖<η ∧ ‖fderiv ℝ updated x-fderiv ℝ old x‖<η) ∧
        ∀ k≤N,b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian u) x‖≤Hu := by
  obtain ⟨ρ₁,hρ₁,_,orderBuy⟩ := native_actual_state_row_sampling_radius
    (q:=q) A j L α R η hα hη
  let ρ := min ρ₀ ρ₁
  have ρpos : 0<ρ := lt_min hρ₀ hρ₁
  have ρold : ρ≤ρ₀ := min_le_left _ _
  have ρnew : ρ≤ρ₁ := min_le_right _ _
  refine ⟨ρ,ρpos,ρold,ρold.trans hρ₀One,?_⟩
  intro m N
  obtain ⟨Hu,hHu,buy⟩ := orderBuy m N
  refine ⟨Hu,hHu,?_⟩
  intro c s hs μ b hμ hμOne hb hbOne hbuf F hF relative source p low «D»
  have physical := book F hF relative c s hs source μ hμ hμOne
    p.position p.smooth (low.trans ρold) m b hb hbuf «D»
  refine ⟨physical,?_⟩
  intro i pair Fbar f fbar u O opened inside frame strength ν regular normal x hx xO cols old updated oldReg
  let fc := nativePosition (F ∘ ((A.chart i).symm : Eu n → M)) (c i) s
  have centered : fc=f-fun _ => (s:ℝ)⁻¹ • F ((A.chart i).symm (c i)) :=
    native_centered_position_eq A c s F i
  have df : fderiv ℝ fc=fderiv ℝ f := by
    funext y
    rw [centered]
    change fderiv ℝ (fun z => f z - (s:ℝ)⁻¹ • F ((A.chart i).symm (c i))) y = fderiv ℝ f y
    rw [fderiv_sub_const]
  have ddf : ShapeResponse.rawHessian fc=ShapeResponse.rawHessian f := congrArg (fderiv ℝ) df
  have first : fderiv ℝ f x∈firstJets L α := by
    have raw := physical.referenceFirst i x hx
    change fderiv ℝ fc x∈firstJets L α at raw
    simpa only [df] using raw
  have rawNorms := ShapeResponse.raw_jet_norms fc x
  have oldJets := source i x hx
  have halfR : (1:ℝ)/2≤R := (by norm_num : (1:ℝ)/2≤1).trans oneR
  have two : ‖ShapeResponse.rawHessian f x‖≤R := by
    rw [←ddf]
    exact rawNorms.1.le.trans (oldJets.1.trans halfR)
  have three : ‖fderiv ℝ (ShapeResponse.rawHessian f) x‖≤R := by
    rw [←ddf]
    exact rawNorms.2.le.trans (oldJets.2.trans halfR)
  exact buy c s hs μ b hμ hμOne hb hbOne hbuf F hF p (low.trans ρnew) «D» i
    O opened inside frame strength regular normal x hx xO first two three cols oldReg


end Physical

#print axioms sampled_displacement_all_orders
#print axioms native_centered_position_eq
#print axioms native_divided_displacement_first_eq
#print axioms native_reference_smooth_on_chart
#print axioms native_actual_state_row_sampling_radius
#print axioms exists_same_low_class_shape_sampling

end CriticalEmbedding.Installation.TerminalSampledShape
