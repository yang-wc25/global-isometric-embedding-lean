import CriticalEmbedding.Coefficients.NativePoweredLatticeWeight

/-!
# Frozen Sheet Fees & Positive Band Mean Observer Prices

Extracted cleanly from `NativeSmoothedShapeElection.lean` (`section ReachedPhysicalCoefficients`),
with zero dependence on `NativeMeasuredSmoothedShape`, `NativePurchasedShapeHistory`, or
`OriginalTerminalTemplates`, preserving exact namespaces and public signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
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

private theorem frozen_sheet_fees {I:Type*} (levels:Finset I) {a b μ M gain T E X Y Q S H:ℝ}
    (fixed:I→ℝ) (hm:0≤μ) (upper:μ≤M) (ha:0≤a) (hb:0≤b) (hg:0≤gain)
    (ht:0≤T) (he:0≤E) (hx:0≤X) (hy:0≤Y) (hq:0≤Q) (hs:0≤S)
    (hH:0≤H) (hfixed:∀i∈levels,0≤fixed i) :
    a*((1+μ)*(gain*T)*H+gain*μ*X*E)*S+
        b*(Q*(∑i∈levels,gain*μ*fixed i)*Y) ≤
      gain*(a*(((1+M)*T*H+M*X*E)*S)+b*(Q*(∑i∈levels,M*fixed i)*Y)) := by
  have first:(1+μ)*T*H+μ*X*E≤(1+M)*T*H+M*X*E:=by
    gcongr
  have second:(∑i∈levels,μ*fixed i)≤∑i∈levels,M*fixed i:=
    Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right upper (hfixed i hi)
  have pull:(∑i∈levels,gain*μ*fixed i)=gain*(∑i∈levels,μ*fixed i):=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>mul_assoc _ _ _
  rw [pull]
  calc
    _=gain*(a*(((1+μ)*T*H+μ*X*E)*S)+b*(Q*(∑i∈levels,μ*fixed i)*Y)):=by ring
    _≤_:=by gcongr

/-- At the physical observer scale the two errors use one early price
pair and a single linear sheet-density factor. The quadrature order is
independent of the paid order of the spatial material. -/
theorem ReachedGaussianTarget.original_grid_error_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate cap:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q Ngrid:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee mass:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let K:=closedBall c w
    let ν:=2*P.β/x
    let fees:=fun k:ℕ=>originalFrozenGridFees n J q k Ngrid test slot rate cap ν mass jointFee
      positive (physical_band_radius P band).1
    G.law₀.real univ≤mass →
    WeightedJetBound (J+(q+1)) v (packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) row.density densityFee →
    (∀U⊆packet.window,packet.JointCoefficientPrice (J+(q+1)) v U jointFee) →
    ∀h:ℝ,(hh : 0<h)→E₀.admitsBand R order P x h i a→
    let d:=Real.sqrt (h^x)
    let V:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h^P.β)
    d≤(v:ℝ)→∀step:{s:ℝ//0<s},(step:ℝ)≤d →
      WeightedJetBound J ⟨d^2, pow_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)) 2⟩ (closedBall c (w/2))
        (frozenSourceGridError G.law₀ V K (isCompact_closedBall _ _) step d)
        (max 1 densityFee*((d/(v:ℝ))^(q+1)*(∑k:Fin (J+1),(fees k.val).1)+
          ((step:ℝ)/d)^Ngrid*(∑k:Fin (J+1),(fees k.val).2))) := by
  classical
  intro G packet row c w K ν fees limit density joint h hh bandAdmitted d V small step fine
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hν:0<ν:=(physical_band_radius P band).1
  have μpos:0≤G.law₀.real univ:=measureReal_nonneg
  have Mpos:0≤mass:=μpos.trans limit
  have gpos:0≤max 1 densityFee:=zero_le_one.trans (le_max_left _ _)
  have nn(k:ℕ):0≤(fees k).1 ∧ 0≤(fees k).2:=
    originalFrozenGridFees_positive J q k Ngrid test slot rate cap ν mass jointFee positive hν Mpos
  have sm:=cutTranslatedPacketSlot_regular (originalPositionMenu G a row) test slot (h^P.β)
  have gr:=frozenSourceGridError_jet G.law₀ G.compactAngle V sm K (isCompact_closedBall _ _) step d
  have h₁:0≤(d/(v:ℝ))^(q+1):=pow_nonneg (div_nonneg dd.le v.property.le) _
  have h₂:0≤((step:ℝ)/d)^Ngrid:=pow_nonneg (div_nonneg step.property.le dd.le) _
  refine ⟨mul_nonneg gpos (add_nonneg (mul_nonneg h₁ (Finset.sum_nonneg fun l _=>(nn l.val).1))
    (mul_nonneg h₂ (Finset.sum_nonneg fun l _=>(nn l.val).2))),?_⟩
  intro k hk z hz
  let Gc:=fun (c₁ x₁:Model)=>∫θ:packet.commonBody,V ((θ.val,(d,c₁)),siteOffset d x₁ c₁) ∂G.law₀
  let jet:=fun c₁:Model=>iteratedFDeriv ℝ k (Gc c₁) z
  have actual:=H₁.paid_frozen_offset_global R E₀ order j C i a cut P band rate cap positive early
    test slot J q v one densityFee jointFee density joint h hh bandAdmitted small z hz k hk
  have zeroJet:∀c₁∉K,jet c₁=0:=by
    intro c₁ hc
    let y:=siteOffset d z c₁
    have off:z-d•y=c₁:=by dsimp [y,siteOffset];rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul];abel
    have hzero: frozenSlotTrack G.law₀ V k z y d=0:=(actual.1 y (by rwa [off])).1
    let read:=fun p:Model×Model=>∫θ:packet.commonBody,V ((θ.val,(d,p.1)),p.2) ∂G.law₀
    have eval:=frozenSlotTrack_eq G.law₀ G.compactAngle V sm k z y d
    change frozenSlotTrack G.law₀ V k z y d=frozenSiteTensor read k (z-d•y,y) at eval
    rw [off] at eval
    have hj:d^k • jet c₁=0:=(frozenSiteTensor_physical read ⟨d,dd⟩ k c₁ z).trans (eval.symm.trans hzero)
    exact (smul_eq_zero.mp hj).resolve_left (pow_ne_zero _ dd.ne')
  have whole:(∫c₁ in K,jet c₁)=∫c₁:Model,jet c₁:=setIntegral_eq_integral_of_forall_compl_eq_zero zeroJet
  let err:=iteratedFDeriv ℝ k (frozenSourceGridError G.law₀ V K (isCompact_closedBall _ _) step d) z
  have eqn:err= (((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,jet (physicalLatticeSite (step:ℝ) m))-
      (d^n)⁻¹ • ∫c₁:Model,jet c₁:=by
    have g:=gr.2 z k
    change err=_ • (∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,jet (physicalLatticeSite (step:ℝ) m))-
      (d^n)⁻¹ • ∫c₁ in K,jet c₁ at g
    simpa only [whole] using g
  have hhpaid:=H₁.fixed_center_slot_lattice_error R E₀ order j C i a cut P band rate cap positive early
    test slot J q Ngrid v one densityFee jointFee density joint h hh bandAdmitted small z hz k hk step fine
  let N:=J+(q+1)
  let L:=max 1 jointFee
  let T:=(N.factorial:ℝ)*groundParameterPrice rate cap positive ν hν test slot N (q+1)*L^N
  let fixed:=fun b:ℕ=>∑l:Fin (q+1),
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose*L^l.val
  let esc:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let mass₈:=(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose+
    ∫y:Model,Real.exp (-(rate/8)*‖y‖^2)
  let κ:=(exists_translated_lattice_quadrature_bound_banach.{0} n Ngrid).choose
  let g₄:=∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
  let extra:=1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ)
  have nf(b:ℕ):0≤fixed b:=Finset.sum_nonneg fun l _=>mul_nonneg
    (frozen_gaussian_width_coefficient rate cap positive test slot l.val k b).choose_spec.1.le
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have nt:0≤T:=mul_nonneg (mul_nonneg (by positivity)
    (ground_parameter_slot_prices rate cap positive ν hν test slot N (q+1)).choose_spec.1.le)
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have nm:0≤mass₈:=add_nonneg (exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose_spec.1.le
    (integral_nonneg fun _=>(Real.exp_pos _).le)
  have q₁:0≤κ:=(exists_translated_lattice_quadrature_bound_banach.{0} n Ngrid).choose_spec.1.le
  have q₂:0≤g₄:=integral_nonneg fun _=>(Real.exp_pos _).le
  have stepFee := frozen_sheet_fees (a := (d / (v : ℝ)) ^ (q + 1)) (b := ((step : ℝ) / d) ^ Ngrid)
    (μ := G.law₀.real univ) (M := mass) (gain := max 1 densityFee)
    (T := T) (E := esc) (X := fixed 0) (Y := g₄) (Q := κ) (S := mass₈) (H := extra)
    (Finset.range (Ngrid + n + 1 + 1)) fixed μpos limit h₁ h₂ gpos nt
    (show 0 ≤ esc by dsimp [esc]; positivity) (nf 0) q₂ q₁ nm
    (show 0 ≤ extra by dsimp [extra]; positivity) (fun l _ => nf l)
  have hstep : ‖((v : ℝ) * d) ^ k • err‖ ≤
      (d / (v : ℝ)) ^ (q + 1) * ((1 + G.law₀.real univ) * (max 1 densityFee * T) * extra +
        max 1 densityFee * G.law₀.real univ * fixed 0 * esc) * mass₈ +
      ((step : ℝ) / d) ^ Ngrid * (κ * (∑ l ∈ Finset.range (Ngrid + n + 1 + 1),
        max 1 densityFee * G.law₀.real univ * fixed l) * g₄) := by
    rw [eqn]
    exact hhpaid
  have hbound : ‖((v : ℝ) * d) ^ k • err‖ ≤ max 1 densityFee *
      ((d / (v : ℝ)) ^ (q + 1) * (fees k).1 + ((step : ℝ) / d) ^ Ngrid * (fees k).2) := by
    exact hstep.trans stepFee
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (mul_nonneg v.property.le dd.le) k)] at hbound
  have changeScale:(d^2)^k≤((v:ℝ)*d)^k:=pow_le_pow_left₀ (sq_nonneg _) (by rw [pow_two];gcongr) k
  change (d^2)^k*‖err‖≤_
  apply ((mul_le_mul_of_nonneg_right changeScale (norm_nonneg _)).trans hbound).trans
  apply mul_le_mul_of_nonneg_left _ gpos
  exact add_le_add (mul_le_mul_of_nonneg_left (material_fee_le_sum (fun l : Fin (J+1) => (fees l.val).1) (fun l=>(nn l.val).1) (⟨k,by omega⟩:Fin (J+1))) h₁)
    (mul_le_mul_of_nonneg_left (material_fee_le_sum (fun l : Fin (J+1) => (fees l.val).2) (fun l=>(nn l.val).2) (⟨k,by omega⟩:Fin (J+1))) h₂)

/-- The original center volume has density `d⁻ⁿ` in both physical bands.
The angular law and the two global positions are unchanged by this
change of integration variable. -/
theorem ReachedGaussianPartition.positiveBandMean_fixed_centers
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (u v:Model) {d:ℝ} (hd:0<d) (z:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    E₀.positiveBandMean R order p C par band i a u v d z=
      (d^n)⁻¹ • ∫c:Model,∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z (siteOffset d z c) θ ∂Q.law₀ := by
  intro G ν Q unit α sm strength
  let body:=fun q:Model×Model=>∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d
    (q.1+d•q.2) q.2 θ ∂Q.law₀
  have slot(c:Model):c+d•siteOffset d z c=z:=by
    simp only [siteOffset,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  simpa only [ReachedGaussianPartition.positiveBandMean,shiftedBanachSource,body,sub_add_cancel,slot]
    using shiftedBanachSource_original_volume body hd z

/-- Exchange all observer derivatives with the original angular Haar law
and the center volume on the very same closed occupied ball. Positivity
is used only for the values of the center density. -/
theorem ReachedGaussianPartition.positiveBandMean_center_receipt
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (test:Fin n) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let O:=ball (R i.val).center (E₀.width i.val/2)
    (∀c∈K,0≤strength c) →
      (∀z∈O,
        let V:=fun c θ=>reachedPositiveHermitianRead Q a unit strength α sm u v d z (siteOffset d z c) θ
        E₀.positiveBandMean R order p C par band i a u v d z=(d^n)⁻¹ • ∫c in K,∫θ,V c θ ∂Q.law₀) ∧
      (∀z∈O,∀c∈K,Continuous (fun θ=>reachedPositiveHermitianRead Q a unit strength α sm u v d z
        (siteOffset d z c) θ)) ∧
      (∀z∈O,ContinuousOn (fun c=>∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z
        (siteOffset d z c) θ ∂Q.law₀) K) ∧
      ContDiffOn ℝ ∞ (E₀.positiveBandMean R order p C par band i a u v d) O ∧
      ∀ z∈O,∀k:ℕ,iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z =
        (d^n)⁻¹ • ∫c in K,∫θ,iteratedFDeriv ℝ k
          (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z ∂Q.law₀ := by
  classical
  intro G ν Q unit d α sm strength K O funded
  let packet:=(R i.val).packet
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let e:=site.chart (owner i.val)
  let α₀:=materialChartPart e α
  let menu:=originalPositionMenu Q a unit
  let F:=fun (θ:packet.commonBody) (c q:Model)=>
    reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ
  let V:=fun w:Θ×(Model×Model)=>strength w.2.1*∑s:Fin 4,d^(maskedMomentDegree s)*
    (maskedMomentMultiplier α₀ u v s w.2.2*cutTranslatedPacketSlot menu (maskedMomentSlot u v s)
      (Q.radius a d) ((w.1,(d,w.2.1)),siteOffset d w.2.2 w.2.1))
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have legal:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨hd,((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have sr:ContDiff ℝ ∞ strength:=ContDiff.sum fun j _=>contDiff_const.mul
    (((E₀.sharedTargets R order C j.val).densityRead_spec R E₀ order j.val C i a).1)
  have sa:ContDiff ℝ ∞ α₀:=((E₀.amplitude_data R).2.2.1 i).1
  have sv:ContDiff ℝ ∞ V:=by
    apply (sr.comp (contDiff_fst.comp contDiff_snd)).mul
    refine ContDiff.sum fun s _=>contDiff_const.mul (ContDiff.mul ?_ ?_)
    · exact (maskedMultiplier_smooth α₀ sa u v s).comp (contDiff_snd.comp contDiff_snd)
    · apply (cutTranslatedPacketSlot_regular menu test _ _).comp
      dsimp [siteOffset]
      fun_prop
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have center (θ:packet.commonBody) (c:Model) (hc:c∈K):
      EqOn (F θ c) (fun q=>V (θ.val,(c,q))) e.target:=by
    intro q hq
    have buffer:(d,c)∈unit.buffer:=by
      change (d,c)∈(E₀.unitPacket R order i a).buffer
      rw [(E₀.unitPacket_cylinder R order i a).1]
      exact into hc
    have same:=materialPlanHermitianRead_slots Q a unit α sm test u v legal q (siteOffset d q c) hq
      (fun _=>by rw [offset_original_site hd.ne'];exact buffer) θ
    dsimp only at same
    dsimp only [F,V]
    rw [reachedPositiveHermitianRead_scale,offset_original_site hd.ne',max_eq_right (funded c hc)]
    exact congrArg (fun b:ℝ=>strength c*b) (by simpa only [offset_original_site hd.ne'] using same)
  letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
  letI := Q.law₀_finite
  let G₀ := fun x : Model × Model => ∫ θ : packet.commonBody, V (θ.val, x) ∂Q.law₀
  have sg : ContDiff ℝ ∞ G₀ := compact_param_integral_smooth Q.law₀ (Subtype.val : packet.commonBody→Θ) continuous_subtype_val V sv
  have ck:IsCompact K:=isCompact_closedBall _ _
  let μc:Measure K:=Measure.comap Subtype.val volume
  letI : CompactSpace K:=isCompact_iff_compactSpace.mp ck
  letI : IsFiniteMeasure μc:=by
    constructor
    dsimp only [μc]
    rw [comap_subtype_coe_apply ck.measurableSet,Set.image_univ,Subtype.range_coe]
    exact ck.measure_lt_top
  let result := fun x : Model => ∫ c : K, G₀ (c.val, x) ∂μc
  have sresult : ContDiff ℝ ∞ result := compact_param_integral_smooth μc (Subtype.val : K→Model) continuous_subtype_val G₀ sg
  have target:O⊆e.target:=fun q hq=>(E₀.equation R i).inside (into
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hq)))
  have physical:EqOn (E₀.positiveBandMean R order p C par band i a u v d) (fun q => (d^n)⁻¹ • result q) O:=by
    intro q hq
    have covered:=(E₀.positiveBandMean_admitted R order p C par band i a h hp admitted funded q hq u v test).1
    have off(c:Model)(hc:c∉K):(∫θ,F θ c q ∂Q.law₀)=0:=by
      have miss:(Q.radius a d)•siteOffset d q c∉tsupport (Q.menu a).cutoff:=by
        intro hit
        have hK:=(covered (siteOffset d q c) hit).1
        rw [offset_original_site hd.ne'] at hK
        exact hc hK
      have no (θ:packet.commonBody):F θ c q=0:=by
        dsimp only [F]
        rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead_off Q a unit α sm test u v legal q _ (target hq) miss θ,mul_zero]
      simp only [no,integral_zero]
    rw [E₀.positiveBandMean_fixed_centers R order p C par band i a u v hd q]
    apply congrArg ((d^n)⁻¹ • ·)
    change (∫c:Model,∫θ,F θ c q ∂Q.law₀) = ∫c:K,G₀ (c.val,q) ∂μc
    dsimp only [μc]
    rw [integral_subtype_comap ck.measurableSet (fun c:Model=>G₀ (c,q)),←setIntegral_eq_integral_of_forall_compl_eq_zero off]
    apply setIntegral_congr_fun ck.measurableSet
    intro c hc
    exact integral_congr_ae (ae_of_all _ fun θ=>center θ c hc (target hq))
  have smoothAll:=sresult.const_smul ((d^n)⁻¹)
  refine ⟨?_,?_,?_,smoothAll.contDiffOn.congr physical,?_⟩
  · intro q hq V₀
    rw [physical hq]
    apply congrArg ((d^n)⁻¹ • ·)
    change (∫c:K,G₀ (c.val,q) ∂μc)=_
    dsimp only [μc]
    rw [integral_subtype_comap ck.measurableSet (fun c:Model=>G₀ (c,q))]
    apply setIntegral_congr_fun ck.measurableSet
    intro c hc
    exact integral_congr_ae (ae_of_all _ fun θ=>(center θ c hc (target hq)).symm)
  · intro q hq c hc
    have same:(fun θ:packet.commonBody=>F θ c q)=fun θ=>V (θ.val,(c,q)):=
      funext (fun θ=>center θ c hc (target hq))
    change Continuous (fun θ=>F θ c q)
    rw [same]
    exact sv.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  · intro q hq
    have same:EqOn (fun c=>∫θ,F θ c q ∂Q.law₀) (fun c=>G₀ (c,q)) K:=by
      intro c hc
      exact integral_congr_ae (ae_of_all _ fun θ=>center θ c hc (target hq))
    exact ((sg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).congr same
  intro z hz k
  have same:=physical.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_const_smul_apply' (sresult.contDiffAt.of_le (by simp))]
  apply congrArg ((d^n)⁻¹ • ·)
  change iteratedFDeriv ℝ k (fun x:Model=>∫c:K,G₀ (c.val,x) ∂μc) z=_
  rw [compact_fixed_parameter_jet μc (Subtype.val : K→Model) continuous_subtype_val G₀ sg]
  dsimp only [μc]
  rw [integral_subtype_comap ck.measurableSet (fun c:Model=>iteratedFDeriv ℝ k (fun x:Model=>G₀ (c,x)) z)]
  apply setIntegral_congr_fun ck.measurableSet
  intro c hc
  let F₀:=fun q:Θ×Model=>V (q.1,(c,q.2))
  have sf₀:ContDiff ℝ ∞ F₀:=sv.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  change iteratedFDeriv ℝ k (fun q=>∫θ:packet.commonBody,F₀ (θ.val,q) ∂Q.law₀) z=_
  rw [compact_fixed_parameter_jet Q.law₀ (Subtype.val : packet.commonBody→Θ) continuous_subtype_val F₀ sf₀]
  exact integral_congr_ae (ae_of_all _ fun θ=>(((center θ c hc).eventuallyEq_of_mem
    (e.open_target.mem_nhds (target hz))).iteratedFDeriv ℝ k).eq_of_nhds.symm)

/-- Smoothness and all observer derivatives of the same compact-center integral. -/
theorem ReachedGaussianPartition.positiveBandMean_center_jets
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (test:Fin n) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let O:=ball (R i.val).center (E₀.width i.val/2)
    (∀c∈K,0≤strength c) →
      ContDiffOn ℝ ∞ (E₀.positiveBandMean R order p C par band i a u v d) O ∧
      ∀ z∈O,∀k:ℕ,iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z =
        (d^n)⁻¹ • ∫c in K,∫θ,iteratedFDeriv ℝ k
          (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z ∂Q.law₀ := by
  intro G ν Q unit d α sm strength K O funded
  exact (E₀.positiveBandMean_center_receipt R order p C par band hp i a admitted test u v funded).2.2.2

private theorem observer_center_gaussian_mass (K:Set Model) (ck:IsCompact K) (z:Model)
    {d rate:ℝ} (hd:0<d) (positive:0<rate) :
    let phi:=fun y:Model=>Real.exp (-rate*‖y‖^2)
    (d^n)⁻¹*∫c in K,phi (siteOffset d z c)≤∫y:Model,phi y := by
  classical
  intro phi
  let A:=(fun y:Model=>z-d•y) ⁻¹' K
  have mA:MeasurableSet A:=ck.measurableSet.preimage
    (continuous_const.sub (continuous_id.const_smul d)).measurable
  let H:=fun q:Model×Model=>if q.1∈K then phi q.2 else 0
  have hvol:=shiftedBanachSource_original_volume H hd z
  have same:(∫y:Model,A.indicator phi y)=(d^n)⁻¹*∫c in K,phi (siteOffset d z c):=by
    rw [←integral_indicator ck.measurableSet]
    simpa only [A,H,shiftedBanachSource,Set.indicator,Set.mem_preimage,smul_eq_mul] using hvol
  rw [←same]
  have full:Integrable phi:=integrable_floor_gaussian n positive
  apply integral_mono (full.indicator mA) full
  intro y
  by_cases hy:y∈A
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact (Real.exp_pos _).le

/-- Every spatial order of the actual positive continuum has the
fixed-center price. Its only density cost is the zeroth-order value
of the original polynomial. The Haar mass and Gaussian integral are
those of the purchased sheet and of the original offset space. -/
theorem ReachedGaussianPartition.positiveBandMean_observer_price
    (order p J N:ℕ) (fit:p≤J) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u v:Model) (w:{t:ℝ//0<t}) (within:Real.sqrt (h^x)≤(w:ℝ))
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (fee:ℕ→ℝ×ℝ) (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let maskFee:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*A*A)
    let slots:=∑s:Fin 4,2^N*maskFee*(2*max 1 (P.density a:ℝ)*groundParameterPrice rate value positive
      ν (physical_band_radius par band).1 test (maskedMomentSlot u v s) N 0)
    let price:=physicalDensityPolynomialFee p 0 fee*|slots| *Q.law₀.real univ*
      ∫y:Model,Real.exp (-(rate/2)*‖y‖^2)
    (∀z:(E₀.equation R i).domain,(1/2:ℝ)≤E₀.actualStrength R order p C i a d z.val) →
      ∀z∈ball (R i.val).center (E₀.width i.val/2),∀k≤N,
        (h^x)^k*‖iteratedFDeriv ℝ k (E₀.positiveBandMean R order p C par band i a u v d) z‖≤d^k*price := by
  classical
  intro G P ν Q d A maskFee slots price floor z hz k hk
  let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
    (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
  let strength:=E₀.actualStrength R order p C i a d
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let phi:=fun y:Model=>Real.exp (-(rate/2)*‖y‖^2)
  let m₁:=Q.law₀.real univ
  let value₀:=physicalDensityPolynomialFee p 0 fee
  let bound:=d^k*value₀*|slots|
  let J₀:=fun (c:Model) (θ:P.commonBody)=>iteratedFDeriv ℝ k
    (fun q:Model=>reachedPositiveHermitianRead Q a unit strength α sm u v d q (siteOffset d q c) θ) z
  let dk:=(h^x)^k
  let jac:=(d^n)⁻¹
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nd:0≤dk:=pow_nonneg (Real.rpow_nonneg hp.le _) _
  have nj:0≤jac:=(inv_pos.mpr (pow_pos hd _)).le
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have zIn:=inside (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have paid:=E₀.actualStrength_sqrt_jet R order p 0 J (by omega) C i a w fee ({d}:Set ℝ)
    (fun s hs=>by rw [Set.mem_singleton_iff.mp hs,abs_of_pos hd];exact within) source
    (fun s hs v=>by rw [Set.mem_singleton_iff.mp hs];exact floor v)
  have nn:0≤value₀:=paid.2.2.1.1
  have nb:0≤bound:=mul_nonneg (mul_nonneg (pow_nonneg hd.le _) nn) (abs_nonneg _)
  have nm:0≤m₁:=ENNReal.toReal_nonneg
  have nρ(c:Model)(hc:c∈K):0≤strength c:=(by norm_num : (0:ℝ)≤1/2).trans (floor ⟨c,inside hc⟩)
  have top(c:Model)(hc:c∈K):max 0 (strength c)≤value₀:=by
    rw [max_eq_right (nρ c hc)]
    apply (le_abs_self _).trans
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      paid.2.2.1.2 0 le_rfl (d,c) ⟨Set.mem_singleton _,inside hc⟩
  have ent:=E₀.positiveBandMean_center_jets R order p C par band hp i a admitted test u v nρ
  have point (c:Model)(hc:c∈K)(θ:P.commonBody):
      ‖dk • J₀ c θ‖≤bound*phi (siteOffset d z c):=by
    let y:=siteOffset d z c
    have occupied:c+d•y=z:=by
      dsimp only [y,siteOffset]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    have h:=E₀.fixed_center_positive_hermitian_price R order p C i a cut rate value positive early
      par band hp admitted test u v N w within bumps siteSmall c (inside hc) θ y (occupied.symm ▸ zIn) k hk
    rw [occupied] at h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nd]
    apply h.trans
    change d^k*(max 0 (strength c)*slots*phi y)≤bound*phi y
    have growth:max 0 (strength c)*slots≤value₀*|slots|:=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_right (top c hc) (abs_nonneg _))
    calc
      _≤d^k*(value₀*|slots| *phi y):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right growth (Real.exp_pos _).le) (pow_nonneg hd.le _)
      _=bound*phi y:=by dsimp only [bound];ring
  have ck:IsCompact K:=isCompact_closedBall _ _
  letI := Q.law₀_finite
  letI : IsFiniteMeasure (volume.restrict K):=by
    constructor
    rw [Measure.restrict_apply_univ]
    exact ck.measure_lt_top
  have envelope:Integrable (fun c:Model=>phi (siteOffset d z c)) (volume.restrict K):=by
    apply (integrable_const (1:ℝ)).mono'
    · exact (show Continuous (fun c:Model=>phi (siteOffset d z c)) by dsimp [phi,siteOffset];fun_prop).aestronglyMeasurable
    · exact ae_of_all _ fun c=>by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos positive).le) (sq_nonneg _))
  have angular:∀ᵐ c ∂volume.restrict K,‖∫θ,dk • J₀ c θ ∂Q.law₀‖≤(bound*m₁)*phi (siteOffset d z c):=by
    filter_upwards [ae_restrict_mem ck.measurableSet] with c hc
    exact (norm_integral_le_of_norm_le_const (μ:=Q.law₀) (ae_of_all _ (point c hc))).trans_eq
      (by dsimp only [m₁];ring)
  have price₁:=norm_integral_le_of_norm_le (envelope.const_mul (bound*m₁)) angular
  rw [integral_const_mul] at price₁
  have gauss:=observer_center_gaussian_mass K ck z hd (half_pos positive)
  change jac*(∫c in K,phi (siteOffset d z c))≤∫y,phi y at gauss
  rw [ent.2 z hz k]
  change dk*‖jac • ∫c in K,∫θ,J₀ c θ ∂Q.law₀‖≤_
  calc
    _=jac*‖∫c in K,∫θ,dk • J₀ c θ ∂Q.law₀‖:=by
      simp only [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg nj,abs_of_nonneg nd]
      ring
    _≤jac*((bound*m₁)*∫c in K,phi (siteOffset d z c)):=mul_le_mul_of_nonneg_left price₁ nj
    _=(bound*m₁)*(jac*∫c in K,phi (siteOffset d z c)):=by ring
    _≤(bound*m₁)*∫y,phi y:=mul_le_mul_of_nonneg_left gauss (mul_nonneg nb nm)
    _=d^k*price:=by dsimp only [bound,price,value₀,m₁,phi];ring

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
