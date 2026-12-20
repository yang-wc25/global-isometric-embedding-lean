import CriticalEmbedding.Coefficients.NativeReachedSheetNormalization

/-!
# Reached Band Admission & Source Envelopes

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module Metric GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.PolarGap
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.NewBatch09
  _root_.CriticalEmbedding.SignedPencils.P04
open IsManifold
open scoped NativeRadialOperators

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

private local instance nativeMark_borel (k : ℕ) : BorelSpace (NativeMarkSource 96 k) := by
  unfold NativeMarkSource CriticalEmbedding.Coefficients.Continuation.RectPivotData
  infer_instance

private local instance localFinMetric (N : ℕ) : MetricSpace (Fin N) :=
  (MetricSpace.induced (fun i : Fin N => (i.val : ℝ))
    (Nat.cast_injective.comp Fin.val_injective) inferInstance).replaceTopology
    (by ext s; simp [isOpen_discrete])

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section ReachedPhysicalCoefficients

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

variable (H₁ : ReachedGaussianTarget R E₀)

private local instance roomCommonBody_compact (x : M) :
    CompactSpace (R x).packet.commonBody :=
  isCompact_iff_compactSpace.mp
    (materialProductBody_compact (R x).packet.arity _ (R x).compact)

/-- The preselected Gaussian exponent gives an integrable bound for
each actual offset, before the offset integral is taken. The same
exponent applies on the coarse and fine bands and to every stage. -/
theorem ReachedGaussianTarget.admitted_source_envelope (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate) (value:ℝ)
    (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    ∃B>0,Integrable (fun y:Model=>B*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀ y:Model,
        let d:=Real.sqrt (h₀^x)
        ‖movingCutSlotSpatialJet G a row slot k d (h₀^P.β) z y-
          materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤
          d^(q+1)*(B*Real.exp (-(rate/16)*‖y‖^2)) := by
  intro G row
  let ν:=2*P.β/x
  have allowed:=physical_band_radius P band
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,int,price⟩:=power_spatial_jet_on_slab_at_floor G ν allowed.1 allowed.2.1 a row
    (R i.val).center (E₀.buffer i.val).1 W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) test slot k q
  refine ⟨B,hB,int,?_⟩
  intro h₀ hh bought z hz y d
  have cap:=((E₀.admitsBand_iff R order P band hh i a).mp bought).1
  have bound:=price d ⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),cap⟩ z hz y
  have radius:d^ν=h₀^P.β:=((allowed.2.2 h₀ hh).1)
  rwa [radius] at bound

/-- For an amplitude meeting these four tests, the integrated original
positions have the full spatial Taylor accuracy for the original
signed stage. The derivative price is purchased before the amplitude. -/
theorem ReachedGaussianTarget.admitted_plan_rows_at_floor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate)
    (value:ℝ) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab_at_floor G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

theorem ReachedGaussianTarget.admitted_plan_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

/-- The in-room sum uses one amplitude for every original material label. -/
private theorem ReachedGaussianTarget.admitted_stage_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let coeff:=H₁.coefficient R E₀ order j C i
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let c:=(R i.val).center
    let r:=E₀.width i.val
    ∃B>0,∀h₀:ℝ,0<h₀→(∀a,E₀.admitsBand R order P x h₀ i a)→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G coeff α regular c r
  choose b hb paid using fun a:Fin (R i.val).packet.count=>
    H₁.admitted_plan_rows R E₀ order j C i a P band u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,add_pos_of_pos_of_nonneg zero_lt_one posTotal,?_⟩
  intro h₀ hh adm d err
  let f (a:Fin (R i.val).packet.count) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
  have smoothAt (a:Fin (R i.val).packet.count):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (adm a)).2.1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · rw [show (∑ a, f a) = fun z => ∑ a, f a z from funext fun z => Finset.sum_apply z _ _]
    exact ContDiffOn.sum (fun a _=>smoothAt a)
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (adm a)).2.2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)


theorem ReachedGaussianPartition.admitted_shared_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let d:=Real.sqrt (h₀^x)
      let u:=nativeSlotBasis n p₀
      let v:=nativeSlotBasis n p₁
      let α:=E₀.amplitude R i
      let e:=site.chart (owner i.val)
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let field:=fun z:Model=>∑j:Fin (p+1),d^j.val*
        ∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z
      let target:=fun z:Model=>∑j:Fin (p+1),d^j.val*∑s∈Finset.range (q+4+1),d^s*
        chartTensorField e ((stages j.val).contribution R E₀ order j.val s C i).val z u v
      ContDiffOn ℝ J (field-target) O ∧ ∀z∈O,∀k≤J,
        ‖iteratedFDeriv ℝ k (field-target) z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages coeff J q
  have inside (i:↥E₀.labels) : closedBall (R i.val).center (E₀.width i.val)⊆(E₀.equation R i).domain:=
    (E₀.buffer i.val).2.trans inter_subset_left
  choose fee plus paid using fun (i:↥E₀.labels) (j:Fin (p+1)) (p₀ p₁:Fin n)=>
    (stages j.val).admitted_stage_rows R E₀ order j.val C i P band (nativeSlotBasis n p₀)
      (nativeSlotBasis n p₁) p₀ J q
  let roomFee (i:↥E₀.labels):=∑j:Fin (p+1),∑u:Fin n,∑v:Fin n,fee i j u v
  have rpos (i):0≤roomFee i:=Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun a _=>
    Finset.sum_nonneg fun b _=>(plus i j a b).le
  let B:=1+∑i,roomFee i
  have posTotal:0≤∑i,roomFee i:=Finset.sum_nonneg fun i _=>rpos i
  refine ⟨B,add_pos_of_pos_of_nonneg zero_lt_one posTotal,?_⟩
  intro h₀ hh hd admits i p₀ p₁ d u v α e O field target
  let partialErr (j:Fin (p+1)) (z:Model):=
    (∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z)-
    ∑a,truncatedMaskedSlot (G i) a (coeff i j a) (materialChartPart e α) u v (q+4) d z
  let summand (j:Fin (p+1)) (z:Model):=d^j.val*partialErr j z
  have smoothErr (j:Fin (p+1)):ContDiffOn ℝ J (partialErr j) O:=(paid i j p₀ p₁ h₀ hh (admits i)).1
  have smoothSummand (j:Fin (p+1)):ContDiffOn ℝ J (summand j) O:=contDiffOn_const.mul (smoothErr j)
  have openO:IsOpen O:=isOpen_ball
  have agrees:EqOn (field-target) (∑j:Fin (p+1),summand j) O:=by
    intro z hz
    have full:z∈(E₀.equation R i).domain:=
      inside i (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
    simp only [Pi.sub_apply,field,target,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have taylor:=(stages j.val).truncated_contribution R E₀ order j.val (q+4) C d i ⟨z,full⟩ p₀ p₁
    dsimp only [summand,partialErr]
    rw [taylor,mul_sub]
  have reg:ContDiffOn ℝ J (∑j:Fin (p+1),summand j) O:=by
    rw [show (∑ j:Fin (p+1), summand j) = fun z => ∑ j:Fin (p+1), summand j z from funext fun z => Finset.sum_apply z _ _]
    exact ContDiffOn.sum (fun j _=>smoothSummand j)
  refine ⟨reg.congr agrees,?_⟩
  intro z hz k hk
  have «near»:(field-target)=ᶠ[𝓝 z] ∑j:Fin (p+1),summand j:=eventuallyEq_of_mem (openO.mem_nhds hz) agrees
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_sum_apply
    (fun j _=>((smoothSummand j).contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  have dpos:0≤d:=Real.sqrt_nonneg _
  have done:d≤1:=hd
  have fac:0≤h₀^(x*(q+5:ℕ)/2):=Real.rpow_nonneg hh.le _
  have each (j:Fin (p+1)): ‖iteratedFDeriv ℝ k (summand j) z‖≤fee i j p₀ p₁*h₀^(x*(q+5:ℕ)/2):=by
    change ‖iteratedFDeriv ℝ k (fun w=>(d^j.val) • (partialErr j w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' (((smoothErr j).contDiffAt (openO.mem_nhds hz)).of_le
      (by exact_mod_cast hk)),norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg dpos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dpos done)).trans
      ((paid i j p₀ p₁ h₀ hh (admits i)).2 z hz k hk)
  apply (Finset.sum_le_sum (fun j _=>each j)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ fac
  have room:∑j:Fin (p+1),fee i j p₀ p₁≤roomFee i:=Finset.sum_le_sum fun j _=>
    (material_fee_le_sum (fee i j p₀) (fun v=>(plus i j p₀ v).le) p₁).trans
      (material_fee_le_sum (fun a=>∑b,fee i j a b)
        (fun a=>Finset.sum_nonneg fun b _=>(plus i j a b).le) p₀)
  exact (room.trans (material_fee_le_sum roomFee rpos i)).trans (by dsimp [B]; linarith)

/-- At an admitted amplitude, the signed stages sum to the same real
positive Hermitian positions once per label. -/
theorem ReachedGaussianPartition.positiveBandMean_admitted (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→ z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin (p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  classical
  intro G stages K Q
  let e:=site.chart (owner i.val)
  let ν:=2*P.β/x
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun j:Fin (p+1)=>(stages j.val).coefficient R E₀ order j.val C i a
  let upg:=fun j:Fin (p+1)=>powerGaussianCoefficients G ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (coeff j)
  let unit:=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    (E₀.unitPacket R order i a)
  let c:=(R i.val).center
  let r₀:=E₀.width i.val
  have hr:0<r₀:=(E₀.buffer i.val).1
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  intro h₀ hh adm d strength funded z hz u v test
  have W:=(stages 0).coefficient_material_slab R E₀ order 0 C i a ν (physical_band_radius P band).2.1
  obtain ⟨trackWidth,legal⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have native:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have target:z∈e.target:=(E₀.equation R i).inside (inside
    (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hz)))
  have collar (y:Model) (hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff):z-d•y∈K:=by
    have offset:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ hit
    exact W.track d ⟨dd,trackWidth⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  refine ⟨fun y hy=>⟨collar y hy,max_eq_right (funded _ (collar y hy))⟩,?_⟩
  let raw:=fun j:Fin (p+1)=>fun y:Model=>∫θ,materialPlanHermitianRead Q a (upg j) α sm u v d z y θ ∂Q.law₀
  let base:=fun y:Model=>∫θ,materialPlanHermitianRead Q a unit α sm u v d z y θ ∂Q.law₀
  have int (j:Fin (p+1)):Integrable (raw j):=by
    obtain ⟨_,_,data⟩:=(stages j.val).admitted_plan_rows R E₀ order j.val C i a P band u v test 0 0
    exact (data h₀ hh adm).1 z hz
  have bind (j:Fin (p+1)) (y:Model):raw j y=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)*base y:=by
    dsimp only [raw,base]
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    let val:=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)
    let wt:=(Q.menu a).mark θ (d,z-d•y)
    let read:=(materialAmplitudePrimary ((Q.plan a).family d (z-d•y)) α sm).chartMean e θ z u v
    change (((upg j).density (θ.val,(d,z-d•y)))*wt.weight)*read=val*((unit.density (θ.val,(d,z-d•y))*wt.weight)*read)
    have equal:(upg j).density (θ.val,(d,z-d•y))=val*unit.density (θ.val,(d,z-d•y)):=rfl
    rw [equal]
    ring
  have point (y:Model): (∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=
      ∑j:Fin (p+1),d^j.val*raw j y:=by
    simp_rw [reachedPositiveHermitianRead_scale]
    rw [integral_const_mul]
    change max 0 (strength (z-d•y))*base y=_
    simp_rw [bind,←mul_assoc]
    rw [←Finset.sum_mul]
    change max 0 (strength (z-d•y))*base y=strength (z-d•y)*base y
    by_cases hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff
    · rw [max_eq_right (funded _ (collar y hit))]
    · have zero:base y=0:=by
        dsimp only [base]
        simp only [materialPlanHermitianRead_off Q a unit α sm test u v native z y target hit,integral_zero]
      rw [zero,mul_zero,mul_zero]
  change (∫y:Model,∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=_
  simp_rw [point]
  rw [integral_finsetSum _ (fun j _=>(int j).const_mul (d^j.val))]
  exact Finset.sum_congr rfl fun j _=>integral_const_mul _ _


/-- The powered plan on an admitted physical band integrates to the
four finite-width terms of the original mark with the purchased cutoff.
This identity is on the whole open observation ball. -/
theorem ReachedGaussianTarget.powered_mean_eq_slots (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (test:Fin n) (u v:Model)
    {h:ℝ} (hp:0<h) (bandAdmitted:E₀.admitsBand R order P x h i a) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let α:=E₀.amplitude R i
    let d:=Real.sqrt (h^x)
    EqOn (bandHermitianMean G P band a row α ((E₀.amplitude_data R).1 i).1 u v d)
      (finiteWidthMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v d (h^P.β))
      (ball (R i.val).center (E₀.width i.val/2)) := by
  intro G row α d z hz
  let ν:=2*P.β/x
  have ex:=physical_band_radius P band
  let Q:=powerGaussianFamily G ν ex.1 ex.2.1
  let E':=powerGaussianCoefficients G ν ex.1 ex.2.1 row
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  obtain ⟨localCap,planCap⟩:=(E₀.admitsBand_iff R order P band hp i a).mp bandAdmitted
  have slab:=H₁.coefficient_material_slab R E₀ order j C i a ν ex.2.1
  have full:z∈closedBall (R i.val).center (E₀.width i.val):=
    Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (Metric.ball_subset_closedBall hz)
  have target:=(E₀.equation R i).inside ((E₀.buffer i.val).2 full).1
  have zeroInside:∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→(d,z-d•y)∈E'.buffer:=by
    intro y cut
    have offset:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ cut
    have centered:=slab.track d ⟨dd,localCap⟩ z (Metric.ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
    exact slab.buffer d (by rwa [abs_of_pos dd]) _ centered
  have integrable (k:Fin 4):Integrable (movingCutAngularSlot Q a E' (maskedMomentSlot u v k)
      d (Q.radius a d) z):=
    moving_cut_integrable_at_radius Q a E' test _ z d (d^ν) (Real.rpow_pos_of_pos dd _)
  have eqn:=(materialPlanHermitian_integral_regular Q a E' α ((E₀.amplitude_data R).1 i).1
    test u v (d:=d) ⟨dd,planCap⟩ z target zeroInside integrable).2
  have radius:Q.radius a d=h^P.β:=(ex.2.2 h hp).1
  change (∫y:Model,∫θ,materialPlanHermitianRead Q a E' α ((E₀.amplitude_data R).1 i).1 u v d z y θ ∂Q.law₀)=_
  rw [eqn,radius]
  rfl

private theorem material_weighted_finite_sum {κ:Type*} [Fintype κ] {O:Set Model}
    (opened:IsOpen O) (w:{s:ℝ//0<s}) (J:ℕ) (f:κ→Model→ℝ) (B:κ→ℝ)
    (each:∀i,ContDiffOn ℝ J (f i) O ∧ WeightedJetBound J w O (f i) (B i)) :
    ContDiffOn ℝ J (fun z=>∑i,f i z) O ∧
      WeightedJetBound J w O (fun z=>∑i,f i z) (∑i,B i) := by
  classical
  refine ⟨ContDiffOn.sum (s:=Finset.univ) (fun i _=>(each i).1),
    Finset.sum_nonneg (fun i _=>(each i).2.1),?_⟩
  intro k hk z hz
  rw [show (fun z => ∑ i, f i z) = ∑ i, f i from funext fun z => (Finset.sum_apply z _ _).symm]
  rw [iteratedFDeriv_sum_apply (fun i _=>((each i).1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>(each i).2.2 k hk z hz)

/-- The two positive-width positions use one finite Taylor polynomial
per density degree, padded by four terms for the Hermitian slots. The
price depends on a pre-purchased bound for the number of labels. -/
theorem ReachedGaussianPartition.padded_positive_band (order p N J:ℕ) (orderPaid:N+p+5≤J)
    (C:ℝ) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u₀ u₁:Fin n) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=(E₀.equation R i).domain
    let V:=ball c (width/2)
    let e:=site.chart (owner i.val)
    let u:=nativeSlotBasis n u₀
    let v:=nativeSlotBasis n u₁
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let ν:=2*P.β/x
    let fee:=fun j:Fin (p+1)=>physicalPaddedTaylorPrice N (p-j.val) u v u₀ mask mass (prices j.val)
      joint rate value ν positive (physical_band_radius P band).1
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w O (fun z=>(w:ℝ)^j •
      (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    ∀h:ℝ,0<h→(∀a,E₀.admitsBand R order P x h i a)→
    let d:=Real.sqrt (h^x)
    (∀a,∀z∈closedBall c width,0≤E₀.actualStrength R order p C i a d z) →
    let physical:=fun z=>∑a,E₀.positiveBandMean R order p C P band i a u v d z
    let padded:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+4+1),d^l*
      chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
    ContDiffOn ℝ N (physical-padded) V ∧ WeightedJetBound N w V (physical-padded)
      ((d/(w:ℝ))^(p+5)*((count:ℝ)*∑j:Fin (p+1),|fee j|)) := by
  classical
  intro G stages c width O V e u v amp mask ν fee lawMass sheetMass gaussian weights h hh admitted d floorAt physical padded
  let β:=materialChartPart e (E₀.amplitude R i)
  let row:=fun (j:Fin (p+1)) (a:Fin (R i.val).packet.count)=>
    (stages j.val).coefficient R E₀ order j.val C i a
  let term:=fun (j:Fin (p+1)) (a:Fin (R i.val).packet.count) (z:Model)=>d^j.val •
    ((finiteWidthMaskedSlot G a (row j a) β u v d (h^P.β)-
      truncatedMaskedSlot G a (row j a) β u v (p-j.val+4) d) z)
  let ratio:=d/(w:ℝ)
  have rn:0≤ratio:=div_nonneg (Real.sqrt_nonneg _) w.property.le
  have each (j:Fin (p+1)) (a:Fin (R i.val).packet.count):
      ContDiffOn ℝ N (term j a) V ∧ WeightedJetBound N w V (term j a) (ratio^(p+5)*|fee j|):=by
    have hj:j.val≤p:=by omega
    have need:N+(p-j.val+5)≤J-j.val:=by omega
    have raw:=weights j.val hj a
    have price:WeightedJetBound (N+(p-j.val+5)) w O (fun z=>(w:ℝ)^j.val •
        (stages j.val).densityRead R E₀ order j.val C i a z) (prices j.val):=
      ⟨raw.1,fun k hk=>raw.2 k (hk.trans need)⟩
    have reduced:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (N+(p-j.val+5)) w K joint:=by
      intro K sub label size original same l
      have paid:=gaussian K sub label size original same l
      exact ⟨paid.1,fun k hk=>paid.2 k (hk.trans (by omega))⟩
    have body:=(stages j.val).padded_physical_position R E₀ order p j.val hj C i a
      cut P band rate value positive early u₀ u v N w one bumps siteSmall mass (prices j.val) joint
      mpos lawMass (sheetMass a) price reduced h hh (admitted a)
    have major:=mul_le_mul_of_nonneg_left (le_abs_self (fee j)) (pow_nonneg rn (p+5))
    exact ⟨body.1,body.2.1.trans major,fun k hk z hz=>(body.2.2 k hk z hz).trans major⟩
  have eachGrade (j:Fin (p+1)):=material_weighted_finite_sum isOpen_ball w N (term j)
    (fun _=>ratio^(p+5)*|fee j|) (each j)
  have total:=material_weighted_finite_sum isOpen_ball w N (fun j:Fin (p+1)=>fun z=>∑a,term j a z)
    (fun j=>∑_:Fin (R i.val).packet.count,ratio^(p+5)*|fee j|) eachGrade
  have same:EqOn (physical-padded) (fun z=>∑j:Fin (p+1),∑a,term j a z) V:=by
    intro z hz
    have «near»:z∈O:=((E₀.buffer i.val).2 ((Metric.closedBall_subset_closedBall
      (half_le_self (E₀.buffer i.val).1.le)) (Metric.ball_subset_closedBall hz))).1
    have positiveRows (a:Fin (R i.val).packet.count):= (E₀.positiveBandMean_admitted R order p C
      P band i a h hh (admitted a) (floorAt a) z hz u v u₀).2
    have exactRow (j:Fin (p+1)) (a:Fin (R i.val).packet.count):=
      (stages j.val).powered_mean_eq_slots R E₀ order j.val C i a P band u₀ u v hh (admitted a) hz
    have coefficients (j:Fin (p+1)):= (stages j.val).truncated_contribution R E₀ order j.val
      (p-j.val+4) C d i ⟨z,«near»⟩ u₀ u₁
    simp only [Pi.sub_apply,physical,padded,d,positiveRows]
    rw [Finset.sum_comm]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←coefficients j,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change d^j.val*_-d^j.val*_=d^j.val*(_-_)
    rw [exactRow j a,mul_sub]
  have cardBound:(∑j:Fin (p+1),∑_:Fin (R i.val).packet.count,ratio^(p+5)*|fee j|)≤
      ratio^(p+5)*((count:ℝ)*∑j:Fin (p+1),|fee j|):=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have eqn:(∑j:Fin (p+1),((R i.val).packet.count:ℝ)*(ratio^(p+5)*|fee j|))=
        ratio^(p+5)*(((R i.val).packet.count:ℝ)*∑j:Fin (p+1),|fee j|):=by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eqn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast counted)
      (Finset.sum_nonneg (fun j _=>abs_nonneg (fee j)))) (pow_nonneg rn _)
  refine ⟨total.1.congr same,total.2.1.trans cardBound,?_⟩
  intro k hk z hz
  rw [((eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (total.2.2 k hk z hz).trans cardBound

def materialBasisSlot (u v:Model) : ChartForm Model→L[ℝ]ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Model→L[ℝ]ℝ) u)

private theorem material_four_above (f:ℕ→ℝ) (q:ℕ) :
    ∑k∈Finset.range (q+4+1),f k =
      (∑k∈Finset.range (q+1),f k)+∑b:Fin 4,f (q+1+b.val) := by
  rw [show q+4+1=q+1+4 by omega,Finset.sum_range_add]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun x => f (q + 1 + x)) 4).symm

private theorem material_ratio_power (t:ℝ) (hn:0≤t) (ho:t≤1) {a b:ℕ} (h:a≤b) :
    t^b≤t^a := by
  calc
    t^b=t^a*t^(b-a):=by rw [←pow_add,show a+(b-a)=b by omega]
    _≤t^a:=mul_le_of_le_one_right (pow_nonneg hn _) (pow_le_one₀ hn ho)

/-- The first omitted physical Taylor degrees are priced with the same
normalized tensor that supplies the triangular material recursion. -/
private theorem ReachedGaussianTarget.material_above_price (order j l p N:ℕ)
    (above:p+1≤j+l) (C:ℝ) (i:↥E₀.labels) (u v:Model)
    (w:{s:ℝ//0<s}) {d:ℝ} (dn:0≤d) (dw:d≤w) (bound:ℝ)
    (paid:WeightedJetBound N w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^(j+l) • H₁.localPrimary R E₀ order j l C i z) bound) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let term:=fun z=>d^j*(d^l*chartTensorField e (H₁.contribution R E₀ order j l C i).val z u v)
    ContDiffOn ℝ N term O ∧ WeightedJetBound N w O term
      ((d/(w:ℝ))^(p+1)*(‖materialBasisSlot u v‖*bound)) := by
  intro e O term
  let F:=fun z=>(w:ℝ)^(j+l) • H₁.localPrimary R E₀ order j l C i z
  let ev:=materialBasisSlot u v
  let t:=d/(w:ℝ)
  have nonneg:0≤t:=div_nonneg dn w.property.le
  have small:t≤1:=(div_le_one w.property).2 dw
  have opened:IsOpen O:=(E₀.equation R i).openDomain
  have smooth:ContDiff ℝ ∞ F:=(H₁.localPrimary_regular R E₀ order j l C i).const_smul _
  have read:=weighted_jet_linear_image ev F opened smooth.contDiffOn Subset.rfl w N le_rfl paid
  have S:ContDiff ℝ ∞ (ev ∘ F):=ev.contDiff.comp smooth
  have source:JetBudget N w O O (ev ∘ F) (‖ev‖*bound):=⟨S.contDiffOn.of_le (by simp),read⟩
  have valued:=gain_material_jet opened source (t^(j+l)) (pow_nonneg nonneg _)
  have same:EqOn term (fun z=>t^(j+l)*(ev (F z))) O:=by
    intro z hz
    dsimp only [term]
    rw [H₁.own_tensor_chart R E₀ order j l C i ((E₀.equation R i).inside hz)]
    change d^j*(d^l*_)=t^(j+l)*((w:ℝ)^(j+l)*_)
    rw [←mul_assoc,←pow_add,←mul_assoc,show t^(j+l)*(w:ℝ)^(j+l)=d^(j+l) by
      dsimp only [t]; rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]]
    rfl
  have major:=mul_le_mul_of_nonneg_right (material_ratio_power t nonneg small above) read.1
  refine ⟨valued.1.congr same,valued.2.1.trans major,?_⟩
  intro k hk z hz
  rw [((eventuallyEq_of_mem (opened.mem_nhds hz) same).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (valued.2.2 k hk z hz).trans major

/-- Drop the four degrees used to expand the Hermitian mask. Every removed
coefficient has total width degree above the original truncation. Its
normalized native tensor bound pays the full observation derivative. -/
theorem ReachedGaussianPartition.triangular_positive_band (order p N J:ℕ) (orderPaid:N+p+5≤J)
    (C:ℝ) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u₀ u₁:Fin n) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=(E₀.equation R i).domain
    let V:=ball c (width/2)
    let e:=site.chart (owner i.val)
    let u:=nativeSlotBasis n u₀
    let v:=nativeSlotBasis n u₁
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let ν:=2*P.β/x
    let fee:=fun j:Fin (p+1)=>physicalPaddedTaylorPrice N (p-j.val) u v u₀ mask mass (prices j.val)
      joint rate value ν positive (physical_band_radius P band).1
    let overFee:=fun (j:Fin (p+1)) (b:Fin 4)=>
      ‖materialBasisSlot u v‖*((1+mass*|prices j.val|)*
        nativeMaterialCoefficientPrice n count N (p-j.val+1+b.val) amp mass joint rate value positive)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w O (fun z=>(w:ℝ)^j •
      (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    ∀h:ℝ,0<h→(∀a,E₀.admitsBand R order P x h i a)→
    let d:=Real.sqrt (h^x)
    d≤w → (∀a,∀z∈closedBall c width,0≤E₀.actualStrength R order p C i a d z) →
    let physical:=fun z=>∑a,E₀.positiveBandMean R order p C P band i a u v d z
    let low:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+1),d^l*
      chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
    ContDiffOn ℝ N (physical-low) V ∧ WeightedJetBound N w V (physical-low)
      ((d/(w:ℝ))^(p+1)*(((count:ℝ)*∑j:Fin (p+1),|fee j|)+
        ∑j:Fin (p+1),∑b:Fin 4,overFee j b)) := by
  classical
  intro G stages c width O V e u v amp mask ν fee overFee lawMass sheetMass gaussian weights h hh admitted d dw floorAt physical low
  let t:=d/(w:ℝ)
  have dn:0≤d:=Real.sqrt_nonneg _
  have tn:0≤t:=div_nonneg dn w.property.le
  have to₁:t≤1:=(div_le_one w.property).2 dw
  have inO:V⊆O:=fun z hz=>
    ((E₀.buffer i.val).2 (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
      (ball_subset_closedBall hz))).1
  let degree:=fun (j:Fin (p+1)) (b:Fin 4)=>p-j.val+1+b.val
  let cf:=fun (j:Fin (p+1)) (l:ℕ) (z:Model)=>
    d^l*chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
  let padded:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+4+1),cf j l z
  let extra:=fun (j:Fin (p+1)) (b:Fin 4) (z:Model)=>d^j.val*cf j (degree j b) z
  let A:=(count:ℝ)*∑j:Fin (p+1),|fee j|
  let B:=∑j:Fin (p+1),∑b:Fin 4,overFee j b
  have starts:=E₀.padded_positive_band R order p N J orderPaid C i count counted cut P band
    rate value positive early u₀ u₁ w one bumps siteSmall mass joint mpos prices lawMass sheetMass
    gaussian weights h hh admitted floorAt
  have An:0≤A:=mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _=>abs_nonneg _))
  have reduce:=mul_le_mul_of_nonneg_right (material_ratio_power t tn to₁ (show p+1≤p+5 by omega)) An
  have base:JetBudget N w V V (physical-padded) (t^(p+1)*A):=
    ⟨starts.1,starts.2.1.trans reduce,fun k hk z hz=>(starts.2.2 k hk z hz).trans reduce⟩
  have high (j:Fin (p+1)) (b:Fin 4) :
      JetBudget N w V V (extra j b) (t^(p+1)*overFee j b):=by
    let l:=degree j b
    have hj:j.val≤p:=by omega
    have need:N+l≤J-j.val:=by dsimp only [l,degree]; have hb:=b.isLt; omega
    have absPrice (a:Fin (R i.val).packet.count):
        WeightedJetBound (N+l) w O (fun z=>(w:ℝ)^j.val •
          (stages j.val).densityRead R E₀ order j.val C i a z) |prices j.val|:=by
      have v₀:=weights j.val hj a
      exact ⟨abs_nonneg _,fun k hk z hz=>(v₀.2 k (hk.trans need) z hz).trans (le_abs_self _)⟩
    have read:=fun a=>unscale_material_source (E₀.equation R i).openDomain _
      ((stages j.val).densityRead_spec R E₀ order j.val C i a).1.contDiffOn w j.val _ (absPrice a)
    have grad:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (N+l) w K joint:=by
      intro K fits a size field same ix
      have charged:=gaussian K fits a size field same ix
      exact ⟨charged.1,fun k hk=>charged.2 k (hk.trans (by omega))⟩
    have body:=(stages j.val).normalized_native_tensor R E₀ order j.val l C i count counted cut
      rate value positive early N w w le_rfl one bumps siteSmall mass |prices j.val| joint
      mpos (abs_nonneg _) lawMass sheetMass read grad
    have above:p+1≤j.val+l:=by dsimp only [l,degree]; omega
    have use:=(stages j.val).material_above_price R E₀ order j.val l p N above C i u v w dn dw _ body
    exact ⟨use.1.mono inO,use.2.1,fun k hk z hz=>use.2.2 k hk _ (inO hz)⟩
  have inner (j:Fin (p+1)):=material_weighted_finite_sum isOpen_ball w N (extra j)
    (fun b=>t^(p+1)*overFee j b) (high j)
  let tail:=fun z=>∑j:Fin (p+1),∑b:Fin 4,extra j b z
  have tailPrice:JetBudget N w V V tail (t^(p+1)*B):=by
    have sum:=material_weighted_finite_sum isOpen_ball w N
      (fun j:Fin (p+1)=>fun z=>∑b:Fin 4,extra j b z)
      (fun j=>∑b:Fin 4,t^(p+1)*overFee j b) inner
    simpa only [tail,B,Finset.mul_sum] using sum
  have arith (z:Model):padded z=low z+tail z:=by
    simp only [padded,low,tail,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [material_four_above (fun l=>cf j l z) (p-j.val),mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  let f:Fin 2→Model→ℝ:=![physical-padded,tail]
  let cost:Fin 2→ℝ:=![t^(p+1)*A,t^(p+1)*B]
  have each (b:Fin 2):JetBudget N w V V (f b) (cost b):=by
    fin_cases b
    · exact base
    · exact tailPrice
  have both:=material_weighted_finite_sum isOpen_ball w N f cost each
  have field:(fun z=>∑b:Fin 2,f b z)=physical-low:=by
    funext z
    change (∑b:Fin 2,(![physical-padded,tail] b) z)=physical z-low z
    simp [Fin.sum_univ_succ,Pi.sub_apply]
    rw [arith z]
    ring
  have sumCost:(∑b:Fin 2,cost b)=t^(p+1)*(A+B):=by simp [cost,Fin.sum_univ_succ,mul_add]
  rw [field,sumCost] at both
  exact both

/-- On the actual positive-width plan the two real position germs use the
same Gaussian phase and physical cutoff. The material mask is evaluated
at the observation point, and the positive intensity is evaluated at the
translated packet center. The formula also identifies the whole
Hermitian tensor there, including both derivatives of the material mask. -/
theorem ReachedGaussianPartition.positive_powered_positions_at_offset
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let e:=site.chart (owner i.val)
    let α:=E₀.amplitude R i
    let smooth:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    (∀z:(E₀.equation R i).domain,(1/2:ℝ)≤∑k:Fin (p+1),
      d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        (G.labels z a).1 (G.labels z a).2) →
    ∀z∈ball (R i.val).center (E₀.width i.val/2),
    ∀y:Model,(h^par.β)•y∈tsupport (Q.menu a).cutoff →
      let c:=z-d•y
      let V:=(Q.plan a).family d c
      let pair:=(materialAmplitudePrimary V α smooth).reweight (fun _=>max 0 (strength c))
      (1/2:ℝ)≤strength c ∧ ∀θ:(R i.val).packet.commonBody,
        let m:=(Q.menu a).mark θ (d,c)
        let A:=m.chartAmplitude (Q.menu a).cutoff (Q.menu a).coordinate
          (Q.menu a).grade (Q.menu a).multi true
        let ar:=A false (h^par.β)
        let ai:=A true (h^par.β)
        let re:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • realPosition m.frequency ar ai c d q)
        let im:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • imagPosition m.frequency ar ai c d q)
        (pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re ∧
        (pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im ∧
        (∀k:ℕ,iteratedFDeriv ℝ k (pair.realPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k re z ∧
          iteratedFDeriv ℝ k (pair.imagPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k im z) ∧
        ∀u v:Model,pair.chartMean e θ z u v=strength c*spatialAmplitudeKernel m.frequency ar ai
          d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  classical
  intro G Q d e α smooth strength floor z hz y hit c V pair
  let K:=closedBall (R i.val).center (E₀.width i.val)
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have zIn:z∈(E₀.equation R i).domain:=inside (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have radius:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have occupied:Q.radius a d • y∈tsupport (Q.menu a).cutoff:=by rwa [radius]
  obtain ⟨track,nativeCap⟩:=(E₀.admitsBand_iff R order par band hp i a).mp admitted
  have trackData:=(E₀.sharedTargets R order C 0).coefficient_material_slab R E₀ order 0 C i a
    (2*par.β/x) (physical_band_radius par band).2.1
  have offset:‖d^(2*par.β/x) • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ occupied
  have hc:c∈K:=trackData.track d ⟨dd,track⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  have cIn:c∈(E₀.equation R i).domain:=inside hc
  have floorAt:(1/2:ℝ)≤strength c:=by
    change _≤E₀.actualStrength R order p C i a d (⟨c,cIn⟩:(E₀.equation R i).domain).val
    rw [E₀.actualStrength_eq]
    exact floor ⟨c,cIn⟩
  have nn:0≤strength c:=(by norm_num : (0:ℝ)≤1/2).trans floorAt
  have cWindow:c∈(Q.plan a).tube.centerWindow:=(Q.plan a).tube.centers (subset_closure cIn)
  have evaluated:c+d•y=z:=sub_add_cancel _ _
  have target:c+d•y∈e.target:=by
    rw [evaluated]
    exact (E₀.equation R i).inside zIn
  refine ⟨floorAt,?_⟩
  intro θ m A ar ai re im
  obtain ⟨hr,hi⟩:=(Q.plan a).family_chart_germs ⟨dd,nativeCap⟩ cWindow θ target
  change (V.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    realPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hr
  change (V.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    imagPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hi
  rw [evaluated,radius] at hr hi
  have realNear:(pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re:=by
    filter_upwards [hr] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.realPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  have imagNear:(pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im:=by
    filter_upwards [hi] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.imagPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  refine ⟨realNear,imagNear,fun k=>⟨(realNear.iteratedFDeriv ℝ k).eq_of_nhds,
    (imagNear.iteratedFDeriv ℝ k).eq_of_nhds⟩,?_⟩
  intro u v
  have metricAt:=materialAmplitudePrimary_gaussian (Q.plan a) α smooth ⟨dd,nativeCap⟩ cWindow θ y u v target
  change (materialAmplitudePrimary V α smooth).chartMean e θ (c+d•y) u v=spatialAmplitudeKernel
    m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) d y
    (α (e.symm (c+d•y))) (fderiv ℝ (α ∘ (e.symm:Model→M)) (c+d•y)) u v at metricAt
  rw [evaluated,radius] at metricAt
  have rescale:=(materialAmplitudePrimary V α smooth).chartMean_reweight
    (fun _=>max 0 (strength c)) (fun _=>le_max_left _ _) e θ z
  change ((materialAmplitudePrimary V α smooth).reweight _).chartMean e θ z u v=_
  rw [rescale]
  change max 0 (strength c)*(materialAmplitudePrimary V α smooth).chartMean e θ z u v=_
  rw [max_eq_right nn,metricAt]


/-- A center outside the purchased closed ball contributes zero on the inner
observation ball.  This assertion uses the cutoff of the powered mother. -/
theorem ReachedGaussianPartition.powered_center_off (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (test:Fin n) (bandAdmitted:E₀.admitsBand R order par x h₀ i a) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    ∀c∉closedBall (R i.val).center (E₀.width i.val),
    ∀z∈ball (R i.val).center (E₀.width i.val/2),∀θ:(R i.val).packet.commonBody,∀u v:Model,
      reachedPositiveHermitianRead Q a unit (E₀.actualStrength R order p C i a d)
        (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z (d⁻¹ • (z-c)) θ=0 := by
  intro G ν Q unit d c outside z hz θ u v
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  let y:=d⁻¹ • (z-c)
  have center:z-d•y=c:=by dsimp only [y]; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]; abel
  obtain ⟨track,cap⟩:=(E₀.admitsBand_iff R order par band hh i a).mp bandAdmitted
  have allowed:=physical_band_radius par band
  have slab:=(E₀.sharedTargets R order C 0).coefficient_material_slab R E₀ order 0 C i a ν allowed.2.1
  have off:(Q.radius a d)•y∉tsupport (Q.menu a).cutoff:=by
    intro occupied
    have size:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ occupied
    have hc:=slab.track d ⟨hd,track⟩ z (ball_subset_closedBall hz) y size d ⟨hd.le,le_rfl⟩
    exact outside (center ▸ hc)
  have valid:z∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left)
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead_off Q a unit _ _ test u v
    ⟨hd,cap⟩ z y ((E₀.equation R i).inside valid) off θ,mul_zero]

/-- A specified spatial mesh and the admitted positive-width source give
one finite list of global complex positions.  The spatial Jacobian, the
original density of the sheet, and its actual truncated intensity enter
once in the square of each position amplitude.  All sites and labels
share the same positive Haar quadrature for every observer and derivative. -/
theorem ReachedGaussianPartition.powered_lattice_primary_atoms
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (bandAdmitted:∀a,E₀.admitsBand R order par x h₀ i a)
    (mesh:{r₀:ℝ//0<r₀}) (m observers:ℕ) (ob:Fin observers→OpenPartialHomeomorph M Model)
    (atlas:∀b,ob b∈maximalAtlas IM ∞ M) (W:Fin observers→Set Model)
    (compact:∀b,IsCompact (W b)) (inside:∀b,W b⊆(ob b).target) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=fun a=>powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let grid:=physicalLatticeSites K (isCompact_closedBall _ _) mesh
    let layout:=Fin packet.count × ↥grid
    let names:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
    let slot:=fun l=>(names l).1
    let point:=fun l=>physicalLatticeSite mesh.val (names l).2.val
    let jac:=(mesh.val/d)^n
    let strength:=fun a=>E₀.actualStrength R order p C i a d
    let gain:=fun l=>jac*(packet.density (slot l):ℝ)*strength (slot l) (point l)
    let α:=E₀.amplitude R i
    let smooth:=((E₀.amplitude_data R).1 i).1
    let prim:=fun l=>(materialAmplitudePrimary ((Q.plan (slot l)).family d (point l)) α smooth).reweight
      (fun _=>gain l)
    (∀a c,c∈K→(1/2:ℝ)≤strength a c) →
    (∀l,0<gain l) ∧
    (∀l (θ:packet.commonBody) z u v,(prim l).chartMean (site.chart (owner i.val)) θ z u v=
      jac*reachedPositiveHermitianRead Q (slot l) (unit (slot l)) (strength (slot l)) α smooth
        u v d z (d⁻¹ • (z-point l)) θ) ∧
    ∃ A:GlobalPrimaryObservations (Fin (Fintype.card layout)) (Fin observers) packet.commonBody n M m,
      A.primary=prim ∧ A.chart=ob ∧ A.window=W ∧
      ∀vmax ε:ℝ,0≤vmax→0<ε→∃atoms:OriginalAngularAtoms Q.law₀,
      (∀j,0<Real.sqrt (atoms.weight j)) ∧
      (∑j,(Real.sqrt (atoms.weight j))^2=Q.law₀.real univ) ∧
      (∀b z,z∈W b→∀k≤m,∀v:ℝ,0≤v→ v≤vmax→
        v^k*‖iteratedFDeriv ℝ k (fun z'=>∑l:Fin (Fintype.card layout),
          (atoms.diagonal (prim l) (ob b)-A.continuum Q.law₀ l b) z') z‖<ε) ∧
      ∀ l (wave:Fin atoms.count→ℝ) (carrier:WeightCarrierTable (atoms.weightField (prim l) wave)),
        ∀b z u v,(∑j:Fin (atoms.weightField (prim l) wave).count,
          fourierHermitianPair (weightFourierVelocity (atoms.weightField (prim l) wave) carrier.phase
            (ob b) (some j) z u) (weightFourierVelocity (atoms.weightField (prim l) wave) carrier.phase
            (ob b) (some j) z v))=atoms.diagonal (prim l) (ob b) z u v := by
  classical
  intro G packet ν Q unit d K grid layout names slot point jac strength gain α smooth prim floor
  let e:=site.chart (owner i.val)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have jacPos:0<jac:=pow_pos (div_pos mesh.property dd) _
  have hit(l):point l∈K:=(mem_physicalLatticeSites K (isCompact_closedBall _ _) mesh _).mp (names l).2.property
  have dom(l):point l∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left) (hit l)
  have positive(l):0<strength (slot l) (point l):=
    (by norm_num : (0:ℝ)<1/2).trans_le (floor _ _ (hit l))
  have gp(l):0<gain l:=mul_pos (mul_pos jacPos
    (packet.density_strict (R i.val).haar (R i.val).compact (slot l))) (positive l)
  have buf(l):(d,point l)∈(unit (slot l)).buffer:=by
    change (d,point l)∈(E₀.unitPacket R order i (slot l)).buffer
    rw [(E₀.unitPacket_cylinder R order i (slot l)).1]
    exact dom l
  refine ⟨gp,?_,?_⟩
  · intro l θ z u v
    let a:=slot l
    let c:=point l
    let base:=materialAmplitudePrimary ((Q.plan a).family d c) α smooth
    have back:z-d•(d⁻¹ • (z-c))=c:=by rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]; abel
    let level:=E₀.sharedTargets R order C 0
    let row:=level.coefficient R E₀ order 0 C i a
    have thick:c∈row.compactCenters:=interior_subset
      ((level.thick R E₀ order 0 C i a) (subset_closure (dom l)))
    have raw:=(level.coefficient_original_parameters R E₀ order 0 C i a).1 θ c thick d
    have wt:((unit a).raw (θ.val,(d,c))).weight=1:=congrArg PolynomialMark.weight raw.eq_of_nhds
    have mw:((Q.menu a).mark θ (d,c)).weight=1:=
      (congrArg PolynomialMark.weight ((unit a).marks (d,c) (buf l) θ)).symm.trans wt
    have dens:(unit a).density (θ.val,(d,c))=(packet.density a:ℝ):=by
      change (E₀.unitPacket R order i a).density _=_
      rw [(E₀.unitPacket_cylinder R order i a).2]
    have lhs:=base.chartMean_reweight (fun _=>gain l) (fun _=>(gp l).le) e θ z
    have rhs:=base.chartMean_reweight (fun _=>max 0 (strength a c)) (fun _=>le_max_left _ _) e θ z
    change (base.reweight (fun _=>gain l)).chartMean e θ z u v=_
    have actual:reachedPositiveHermitianRead Q a (unit a) (strength a) α smooth u v d z
          (d⁻¹ • (z-c)) θ=(packet.density a:ℝ)*(max 0 (strength a c)*base.chartMean e θ z u v):=by
      unfold reachedPositiveHermitianRead
      rw [back]
      dsimp only
      rw [mw,dens,mul_one]
      change (packet.density a:ℝ)*(base.reweight (fun _=>max 0 (strength a c))).chartMean e θ z u v=_
      rw [rhs]
      rfl
    rw [lhs,actual]
    change gain l*base.chartMean e θ z u v=jac*((packet.density a:ℝ)*
      (max 0 (strength a c)*base.chartMean e θ z u v))
    rw [max_eq_right (positive l).le]
    dsimp only [gain,a,c]
    ring
  · have joint (l:Fin (Fintype.card layout)) (b:Fin observers) (k:ℕ) :
        ContinuousOn (fun p:Model×packet.commonBody=>iteratedFDeriv ℝ k ((prim l).chartMean (ob b) p.2) p.1)
          ((ob b).target ×ˢ univ):=by
      let a:=slot l
      let row:=unit a
      let insert:=fun θ : ((j:Fin packet.count)→NativeMarkSource 96 (packet.arity j))=>(θ,(d,point l))
      have si:ContDiff ℝ ∞ insert:=contDiff_id.prodMk contDiff_const
      have mark:PolynomialMarkSmooth (row.raw ∘ insert):=
        ⟨row.smooth.width.comp si,row.smooth.weight.comp si,row.smooth.frequency.comp si,
          row.smooth.damping.comp si,row.smooth.chirp.comp si,
          fun j=>(row.smooth.realCoeff j).comp si,fun j=>(row.smooth.imagCoeff j).comp si⟩
      have foot:tsupport α⊆e.source:=by
        rw [show tsupport α=tsupport (E₀.part i : M→ℝ) from ((E₀.amplitude_data R).1 i).2.2.1]
        exact (E₀.subordinate i).trans inter_subset_left
      have cap:=((E₀.admitsBand_iff R order par band hh i a).mp (bandAdmitted a)).2
      exact gaussian_amplitude_observer_jets (Q.plan a) ⟨dd,cap⟩ (row.placed _ (buf l))
        (row.raw ∘ insert) mark (row.marks _ (buf l)) α smooth foot (gain l) (ob b) (atlas b) k
    let A:=finiteRoomObservations prim ob atlas W compact inside m joint
    letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
    letI := Q.law₀_finite
    refine ⟨A,rfl,rfl,rfl,?_⟩
    intro vmax ε hv hε
    let count:=Fintype.card layout
    let tol:=ε/(count+1:ℝ)
    have countPos:0<(count+1:ℝ):=by positivity
    have ht:0<tol:=div_pos hε countPos
    obtain ⟨atoms,amp,mass,errs,diag⟩:=exists_positive_global_primary_weight A Q.law₀ vmax tol hv ht
    refine ⟨atoms,amp,mass,?_,diag⟩
    intro b z hz k hk v hv₀ hv₁
    let err:=fun l:Fin count=>atoms.diagonal (prim l) (ob b)-A.continuum Q.law₀ l b
    have reg(l:Fin count):ContDiffAt ℝ k (err l) z:=by
      have rg:ContDiffOn ℝ m (A.continuum Q.law₀ l b) (ob b).target:=
        (A.family.atInput l b).mean_regular Q.law₀
      have localJet:ContDiffAt ℝ k (atoms.diagonal (prim l) (ob b)) z:=
        ((atoms.diagonal_smooth (prim l) (ob b) (atlas b)).of_le (by simp)).contDiffAt
          ((ob b).open_target.mem_nhds (inside b hz))
      exact localJet.sub ((rg.of_le (by exact_mod_cast hk)).contDiffAt
        ((ob b).open_target.mem_nhds (inside b hz)))
    change v^k*‖iteratedFDeriv ℝ k (fun z'=>∑l:Fin count,err l z') z‖<ε
    rw [iteratedFDeriv_fun_sum_apply (fun l _=>reg l)]
    calc
      _≤∑l:Fin count,v^k*‖iteratedFDeriv ℝ k (err l) z‖:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv₀ k)
      _≤∑_:Fin count,tol:=Finset.sum_le_sum fun l _=>(errs l b z hz k hk v hv₀ hv₁).le
      _=(count:ℝ)*tol:=by simp [nsmul_eq_mul]
      _<(count+1:ℝ)*tol:=mul_lt_mul_of_pos_right (lt_add_one _) ht
      _=ε:=by dsimp [tol]; field_simp [countPos.ne']

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
