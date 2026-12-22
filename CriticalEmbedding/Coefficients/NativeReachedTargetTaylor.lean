import CriticalEmbedding.Coefficients.NativeReachedTargetJets

/-!
# Reached Target Full-Width Taylor & Mask Prices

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
open scoped NativeRadialOperators
open IsManifold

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

/-- The source derivatives are priced up through the supplied width,
without shrinking to a width chosen from continuity at zero. This
works on the exact signed extension used in each global stage. -/
theorem ReachedGaussianTarget.coefficient_full_width_jet_price (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (cap:ℝ) :
    let G:=E₀.gaussian R order i
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let row:=H₁.coefficient R E₀ order j C i a
    (∀d:ℝ,∀z∈K,(d,z)∈row.buffer) ∧ ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (J:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a row) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ:(R i.val).packet.commonBody,∀d,|d|≤cap→∀z∈K,∀y:Model,∀k≤J,
        ‖iteratedFDeriv ℝ k read ((θ.val,(d,z)),y)‖≤B*Real.exp (-(row.floor.choose/4)*‖y‖^2) := by
  intro G K row
  obtain ⟨buffer,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  refine ⟨?_,?_⟩
  · intro d z hz
    rw [buffer]
    exact inside hz
  have price:=original_slot_price_at_width G a row K (isCompact_closedBall _ _) cap
    (fun θ ht d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
        ((damp ⟨θ,ht⟩ ⟨z,inside hz⟩ d).2 y))
  intro test slot J read
  obtain ⟨smooth,B,positive,fee⟩:=price test slot J
  exact ⟨smooth,B,positive,fun θ=>fee θ.val θ.property⟩

/-- Admission of an already fixed amplitude, in either band, is
equivalent to two concrete tests on the original installation tube. -/
theorem ReachedGaussianPartition.band_plan_admission (order:ℕ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    d≤(Q.plan a).cap ↔ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap := by
  intro G Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  change d≤powerPlanCap (G.plan a).tube.cap (2*P.β/x) ↔ _
  rw [powerPlanCap_iff (G.plan a).tube.positive dd (physical_band_radius P band).2.1,
    ((physical_band_radius P band).2.2 h₀ hh).2]

theorem ReachedGaussianPartition.band_stage_offset_buffer (order j:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    {x h₀:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (L:ℝ) (fee:h₀^(x/2-P.β)*L≤E₀.width i.val/2) :
    let d:=Real.sqrt (h₀^x)
    let row:=H₁.coefficient R E₀ order j C i a
    ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀y:Model,‖(h₀^P.β)•y‖≤L→
      ∀s∈Icc (0:ℝ) d,(s,z-s•y)∈row.buffer := by
  intro d row z hz y hy s hs
  have ratio:d/(h₀^P.β)=h₀^(x/2-P.β):=P.growing_radius_identity hh
  dsimp only [d] at ratio
  have center:=power_offset_collar_of_ratio (R i.val).center (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _))
    (Real.rpow_pos_of_pos hh _) (by simpa only [ratio] using fee) hz hy hs
  rw [(H₁.coefficient_damping_all_widths R E₀ order j C i a).1]
  exact ((E₀.buffer i.val).2 center).1


/-- The material half-ball must absorb every center translation
`d / d^ν` times the support radius. This cap uses only the original
ball and cutoff. It is common to all signed Taylor stages. -/
def materialTrackCap (r L ν:ℝ) : ℝ := min 1 ((r/(2*L))^((1-ν)⁻¹))

theorem materialTrackCap_positive {r L ν:ℝ} (hr:0<r) (hL:0<L) :
    0<materialTrackCap r L ν :=
  lt_min one_pos (Real.rpow_pos_of_pos (div_pos hr (by positivity)) _)

theorem materialTrackCap_iff {r L ν d:ℝ} (hr:0<r) (hL:0<L) (hd:0<d) (small:ν<1) :
    d≤materialTrackCap r L ν ↔ d≤1 ∧ (d/d^ν)*L≤r/2 := by
  let b:=r/(2*L)
  have hb:0<b:=div_pos hr (by positivity)
  have tpos:0<1-ν:=sub_pos.mpr small
  have identity:d^(1-ν)=d/d^ν:=by rw [Real.rpow_sub hd,Real.rpow_one]
  have scale:b*L=r/2:=by dsimp [b]; field_simp [hL.ne'] <;> ring
  change d≤min 1 (b^((1-ν)⁻¹)) ↔ _
  rw [le_min_iff]
  apply and_congr_right
  intro _
  constructor
  · intro limit
    have raised:=Real.rpow_le_rpow hd.le limit tpos.le
    rw [Real.rpow_inv_rpow hb.le tpos.ne',identity] at raised
    exact (mul_le_mul_of_nonneg_right raised hL.le).trans_eq scale
  · intro limit
    have gain:d^(1-ν)≤b:=by
      rw [identity]
      exact le_of_mul_le_mul_right (limit.trans_eq scale.symm) hL
    have raised:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le _) gain (inv_nonneg.mpr tpos.le)
    rwa [Real.rpow_rpow_inv hd.le tpos.ne'] at raised

/-- The slab for an elected signed coefficient is certified by the
same cylindrical extension that built its table. Only its material
width and the true cutoff support enter the cap. -/
theorem ReachedGaussianTarget.coefficient_material_slab (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (ν:ℝ) (small:ν<1) :
    let G:=E₀.gaussian R order i
    let c:=(R i.val).center
    let r:=E₀.width i.val
    MaterialWidthSlab G a (H₁.coefficient R E₀ order j C i a) c r ν
      (materialTrackCap r (materialCutoffBound G a) ν) := by
  intro G c r
  let row:=H₁.coefficient R E₀ order j C i a
  let L:=materialCutoffBound G a
  have hr:0<r:=(E₀.buffer i.val).1
  have hL:0<L:=zero_lt_one.trans_le (materialCutoffBound_one G a)
  have inside:closedBall c r⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  obtain ⟨cyl,_,damp⟩:=H₁.coefficient_damping_all_widths R E₀ order j C i a
  refine ⟨materialTrackCap_positive hr hL,min_le_left _ _,?_,?_,?_⟩
  · intro d _ z hz
    rw [cyl]
    exact inside hz
  · intro θ hθ d _ z hz y
    exact (mul_le_mul_of_nonneg_right (half_le_self row.floor.choose_spec.1.le) (sq_nonneg _)).trans
      ((damp ⟨θ,hθ⟩ ⟨z,inside hz⟩ d).2 y)
  · intro d hd z hz y hy s hs
    exact power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 _)
      ((materialTrackCap_iff hr hL hd.1 small).mp hd.2).2 hz hy hs


/-- The density of the selected physical sheet depends only on its center.
Pulling its derivatives to the product space costs only the actual constant
Haar density from that same room. -/
theorem ReachedGaussianTarget.coefficient_density_spatial_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (J:ℕ) (v:{s:ℝ//0<s}) (K:Set Model) (fee:ℝ)
    (bought:WeightedJetBound J v K (H₁.densityRead R E₀ order j C i a) fee) :
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    WeightedJetBound J v (packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)) row.density ((packet.density a:ℝ)*fee) := by
  intro packet row
  let gain:ℝ:=packet.density a
  have gn:0≤gain:=(packet.density a).property
  let Θ:=(l:Fin packet.count)→NativeMarkSource 96 (packet.arity l)
  let proj:(Θ×(ℝ×Model))→L[ℝ]Model:=(ContinuousLinearMap.snd ℝ ℝ Model).comp
    (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  let f:=H₁.densityRead R E₀ order j C i a
  have reg:ContDiff ℝ ∞ f:=(H₁.densityRead_spec R E₀ order j C i a).1
  have eqn:row.density=fun p=>gain • (f ∘ proj) p:=by
    funext p
    change row.density (p.1,(p.2.1,p.2.2))=gain*f p.2.2
    rw [H₁.coefficient_unit_density R E₀ order j C i a p.1 p.2.1 p.2.2,
      (E₀.unitPacket_cylinder R order i a).2]
    exact mul_comm _ _
  have normP:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    change ‖p.2.2‖ ≤ 1 * ‖p‖
    rw [one_mul, Prod.norm_def, Prod.norm_def]
    exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans (le_max_right ‖p.1‖ _))
  refine ⟨mul_nonneg gn bought.1,?_⟩
  intro k hk p hp
  have jet:=proj.iteratedFDerivWithin_comp_right (reg.contDiffOn (s:=univ)) uniqueDiffOn_univ
    (by simpa only [preimage_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ:Set (Θ×(ℝ×Model)))))
    (Set.mem_univ (proj p)) (i:=k) (by simp)
  simp only [preimage_univ,iteratedFDerivWithin_univ] at jet
  have contract:‖iteratedFDeriv ℝ k (f ∘ proj) p‖≤‖iteratedFDeriv ℝ k f (proj p)‖:=by
    rw [jet]
    apply ((iteratedFDeriv ℝ k f (proj p)).norm_compContinuousLinearMap_le (fun _:Fin k=>proj)).trans
    have hprod:(∏_i:Fin k,‖proj‖)≤1:=by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using pow_le_one₀ (norm_nonneg proj) normP
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod (norm_nonneg (iteratedFDeriv ℝ k f (proj p)))
  rw [eqn,iteratedFDeriv_const_smul_apply' ((reg.comp proj.contDiff).contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg gn]
  calc
    _ = gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k (f ∘ proj) p‖) := by ring
    _ ≤ gain*fee := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left contract (pow_nonneg v.property.le _)).trans (bought.2 k hk (proj p) hp.2.2)) gn

/-- All tests for a fixed amplitude are readings of the original
installation tube and the original material ball. -/
def ReachedGaussianPartition.admitsBand (order:ℕ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (x h₀:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : Prop :=
  let G:=E₀.gaussian R order i
  let d:=Real.sqrt (h₀^x)
  d≤1 ∧ d≤(G.plan a).tube.cap ∧ h₀^(x/2-P.β)≤(G.plan a).tube.cap ∧
    h₀^(x/2-P.β)*materialCutoffBound G a≤E₀.width i.val/2

theorem ReachedGaussianPartition.admitsBand_iff (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d:=Real.sqrt (h₀^x)
    E₀.admitsBand R order P x h₀ i a ↔
      d≤materialTrackCap (E₀.width i.val) (materialCutoffBound G a) ν ∧ d≤(Q.plan a).cap := by
  intro G ν Q d
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have width:=materialTrackCap_iff (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one G a))
    dd (physical_band_radius P band).2.1
  have hadm:=E₀.band_plan_admission R order i a P band hh
  dsimp only at hadm
  rw [width,hadm,((physical_band_radius P band).2.2 h₀ hh).2]
  unfold admitsBand
  tauto

/-- The full weighted observation of the admitted source has a price
with explicit dependence on its signed density, the prior joint Gaussian
price and the mass of its original angular law. It applies at the already
chosen amplitude and uses the two original band exponents. -/
theorem ReachedGaussianTarget.paid_integrated_source (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d f
  have allowed:=physical_band_radius P band
  have hprice:0<groundParameterPrice rate value positive ν allowed.1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν allowed.1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by
    dsimp only [B]
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (mul_pos (by positivity) hprice) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))
  have inside:closedBall c w⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:closedBall c w⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have prices:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early ν allowed.1
    test slot N₀ (q+1) v one densityFee jointFee Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  let factor:=(d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q)
  have factor_pos:0≤factor:=by
    dsimp only [factor,materialTaylorOffsetFactor]
    have hm:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    have hv:0<(v:ℝ):=v.property
    positivity
  let env:=fun y:Model=>factor*Real.exp (-(rate/16)*‖y‖^2)
  have envInt:Integrable env:=(integrable_floor_gaussian n (div_pos positive (by norm_num : 0<(16:ℝ)))).const_mul factor
  have estimate (k:ℕ) (hk:k≤J) (z:Model) (hz:z∈closedBall c (w/2)) (y:Model):
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a row slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤env y:=by
    have tracks:=power_spatial_jet_from_slot_prices G ν allowed.1 allowed.2.1 a row c (E₀.buffer i.val).1 W
      rate positive test slot k q v one B bpos (fun θ hθ s hs u hu y' b hb=>
        prices (θ,(s,u)) ⟨hθ,abs_le.mp (hs.trans W.one),hu⟩ y' b (hb.trans (Nat.add_le_add_right hk _)))
    simpa only [env,factor,mul_assoc] using tracks d ⟨dd,bought⟩ z hz y
  have out:=material_integrated_error_from_envelope G ν allowed.1 allowed.2.1 a row c
    (E₀.buffer i.val).1 inside test slot J q v d dd env
    (fun y=>mul_nonneg factor_pos (Real.exp_pos _).le) envInt estimate
  have radius:d^ν=h₀^P.β:=(allowed.2.2 h₀ hh).1
  simpa only [radius,env,integral_const_mul,factor,f] using out


/-- The native cubature error for an uncut frozen coefficient of a
reached density. For a prescribed lattice order N every one of the
N+n+2 integrals uses the same q-jet of the true material map. -/
theorem ReachedGaussianTarget.frozen_material_coefficient_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let price:=fun b:ℕ=>(frozen_gaussian_width_coefficient rate value positive test slot q k b).choose
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,
      let coeff:=fun y:Model=>(v:ℝ)^q • iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
      ContDiff ℝ ∞ coeff ∧ ∀b,∀y:Model,‖iteratedFDeriv ℝ b coeff y‖≤
        gain*G.law₀.real univ*price b*L^q*Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro G P row A K Z gain L price density joint z hz coeff
  letI:=G.law₀_finite
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:K⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨host,point⟩:=H₁.paid_ground_host R E₀ order j C i a rate value positive early q v one
    densityFee jointFee Z (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  have atZero (θ:P.commonBody):(θ.val,((0:ℝ),z))∈Z:=⟨θ.property,⟨by norm_num,zero_le_one⟩,hz⟩
  let source:=fun y:Model=>iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
  let weight:=(v:ℝ)^q
  have hgain:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have hL:1≤L:=le_max_left _ _
  let fee:=fun l:ℕ=>gain*G.law₀.real univ*price l*L^q
  have normalize (b:ℕ): ContDiff ℝ ∞ source ∧ ∀l≤b,∀y:Model,
      weight*‖iteratedFDeriv ℝ l source y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    apply original_frozen_haar_coefficient G.law₀ G.compactAngle rate value positive test slot q k b A
      cut rfl rfl rfl z v gain L hgain hL
    · intro θ hθ
      have pt:=point (θ,(0,z)) (atZero ⟨θ,hθ⟩)
      exact normalizedGroundParameter_mem gain rate value (A.mark (θ,(0,z))) hgain
        pt.1 pt.2.1 pt.2.2.1 pt.2.2.2
    · intro θ hθ l hl
      exact host.2 l hl (θ,(0,z)) (atZero ⟨θ,hθ⟩)
  have ss:ContDiff ℝ ∞ source:=(normalize 0).1
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have hFee (l:ℕ):0≤fee l:=by
    have pp:0<price l:=(frozen_gaussian_width_coefficient rate value positive test slot q k l).choose_spec.1
    have nl:0≤L:=zero_le_one.trans hL
    dsimp [fee]; positivity
  have bounded (b:ℕ) (y:Model):‖iteratedFDeriv ℝ b coeff y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    change ‖iteratedFDeriv ℝ b (fun t=>weight • source t) y‖≤_
    rw [iteratedFDeriv_const_smul_apply' (ss.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (pow_nonneg v.property.le q)]
    exact (normalize b).2 b le_rfl y
  exact ⟨ss.const_smul weight,bounded⟩


/-- The native cubature error for an uncut frozen coefficient of a
reached density. For a prescribed lattice order N every one of the
N+n+2 integrals uses the same q-jet of the true material map. -/
theorem ReachedGaussianTarget.frozen_material_grid_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let price:=fun b:ℕ=>(frozen_gaussian_width_coefficient rate value positive test slot q k b).choose
    let κ:=(exists_translated_lattice_quadrature_bound_banach.{0} n N₁).choose
    let budget:=κ*(∑l∈Finset.range (N₁+n+1+1),price l)*∫u:Model,Real.exp (-(rate/4)*‖u‖^2)
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,∀ step:{t:ℝ//0<t},∀d:ℝ,0<d→(step:ℝ)≤d →
      let coeff:=fun y:Model=>(v:ℝ)^q • iteratedDeriv q (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
      ‖(((step:ℝ)/d)^n) • (∑'m:Fin n→ℤ,coeff (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-
        ∫y:Model,coeff y‖≤((step:ℝ)/d)^N₁*(gain*G.law₀.real univ*L^q)*budget := by
  intro G P row A K Z gain L price κ budget density joint z hz step d hd fine coeff
  let fee:=fun b:ℕ=>gain*G.law₀.real univ*price b*L^q
  obtain ⟨reg,bounded⟩:=H₁.frozen_material_coefficient_price R E₀ order j C i a cut rate value positive early
    test slot q k v one densityFee jointFee density joint z hz
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have hFee (l:ℕ):0≤fee l:=by
    have pp:0<price l:=(frozen_gaussian_width_coefficient rate value positive test slot q k l).choose_spec.1
    have hl:0≤L:=zero_le_one.trans (le_max_left _ _)
    have hg:0≤gain:=zero_le_one.trans (le_max_left _ _)
    dsimp [fee];positivity
  have grid:=frozen_gaussian_grid (rate/4) (by linarith) N₁ coeff reg fee hFee bounded
    ((step:ℝ)/d) (div_pos step.property hd) ((div_le_one hd).mpr fine) (d⁻¹ • z)
  rw [show (fun m:Fin n→ℤ=>coeff (siteOffset d z (physicalLatticeSite (step:ℝ) m)))=
       (fun m=>coeff (d⁻¹ • z+((step:ℝ)/d) • nativeIntegerPoint m)) from
         funext (fun m=>congrArg coeff (siteOffset_grid z (step:ℝ) m))]
  apply grid.trans_eq
  dsimp only [budget,fee,κ]
  simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring



/-- One lattice rule for the whole Taylor polynomial. All offsets in
the rule come from the same physical center grid. The cost is uniform
when the width d lies within the purchased material scale v. -/
theorem ReachedGaussianTarget.frozen_material_polynomial_grid (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (q k N₁:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let A:=originalPositionMenu G a row
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Z:=P.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ K)
    let gain:=max 1 densityFee
    let L:=max 1 jointFee
    let fee:=fun b:ℕ=>gain*G.law₀.real univ*
      (∑l:Fin (q+1),(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose*L^l.val)
    let κ:=(exists_translated_lattice_quadrature_bound_banach.{0} n N₁).choose
    WeightedJetBound q v Z row.density densityFee →
    (∀S⊆P.window,P.JointCoefficientPrice q v S jointFee) →
    ∀z∈K,∀d:ℝ,0<d→ d≤(v:ℝ) →
      let poly:=fun y:Model=>materialTaylorPolynomial q
        (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) d
      ContDiff ℝ ∞ poly ∧ (∀b,∀y:Model,‖iteratedFDeriv ℝ b poly y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2)) ∧
      ∀step:{s:ℝ//0<s},(step:ℝ)≤d →
        ‖(((step:ℝ)/d)^n) • (∑'m:Fin n→ℤ,poly (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-
          ∫y:Model,poly y‖ ≤ κ*((step:ℝ)/d)^N₁*(∑l∈Finset.range (N₁+n+1+1),fee l)*
            ∫y:Model,Real.exp (-(rate/4)*‖y‖^2) := by
  classical
  intro G P row A K Z gain L fee κ density joint z hz d hd small poly
  let Jj:=Fin (q+1)
  let raw:=fun (l:Jj) (y:Model)=>(v:ℝ)^l.val • iteratedDeriv l.val
    (frozenSlotTrack G.law₀ (translatedPacketSlot A slot) k z y) 0
  let weight:=fun l:Jj=>(d/(v:ℝ))^l.val*(l.val.factorial:ℝ)⁻¹
  let price:=fun (l:Jj) (b:ℕ)=>(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have gainNN:0≤gain:=zero_le_one.trans (le_max_left _ _)
  have lNN:0≤L:=zero_le_one.trans (le_max_left _ _)
  have pp (l:Jj) (b:ℕ):0<price l b:=
    (frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose_spec.1
  have weightBounds (l:Jj):0≤weight l ∧ weight l≤1:=by
    have fac:1≤(l.val.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos l.val
    refine ⟨mul_nonneg (pow_nonneg (div_nonneg hd.le v.property.le) _) (by positivity),?_⟩
    exact mul_le_one₀ (pow_le_one₀ (div_nonneg hd.le v.property.le) ((div_le_one v.property).mpr small))
      (by positivity) (inv_le_one_of_one_le₀ fac)
  have each (l:Jj):ContDiff ℝ ∞ (raw l) ∧ ∀b,∀y:Model,
      ‖iteratedFDeriv ℝ b (raw l) y‖≤gain*G.law₀.real univ*price l b*L^l.val*Real.exp (-(rate/4)*‖y‖^2):=by
    have lq:l.val≤q:=by have :=l.isLt;omega
    apply H₁.frozen_material_coefficient_price R E₀ order j C i a cut rate value positive early test
      slot l.val k v one densityFee jointFee _ _ z hz
    · exact ⟨density.1,fun b hb=>density.2 b (hb.trans lq)⟩
    · intro S sub label size original same t
      have bought:=joint S sub label size original same t
      exact ⟨bought.1,fun b hb=>bought.2 b (hb.trans lq)⟩
  have eqn:poly=fun y:Model=>∑l:Jj,weight l • raw l y:=by
    funext y
    change materialTaylorPolynomial q _ d= _
    unfold materialTaylorPolynomial
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [weight,raw]
    rw [smul_smul]
    congr 1
    rw [div_pow]
    field_simp [v.property.ne']
  have reg:ContDiff ℝ ∞ poly:=by rw [eqn]; exact ContDiff.sum (fun l _=>(each l).1.const_smul _)
  have bounded (b:ℕ) (y:Model):‖iteratedFDeriv ℝ b poly y‖≤fee b*Real.exp (-(rate/4)*‖y‖^2):=by
    rw [eqn,iteratedFDeriv_fun_sum_apply (fun l _=>((each l).1.const_smul (weight l)).contDiffAt.of_le (by simp))]
    apply (norm_sum_le _ _).trans
    change _≤(gain*G.law₀.real univ*∑l:Jj,price l b*L^l.val)*Real.exp (-(rate/4)*‖y‖^2)
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [iteratedFDeriv_const_smul_apply' ((each l).1.contDiffAt.of_le (by simp)),norm_smul,
      Real.norm_of_nonneg (weightBounds l).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (weightBounds l).2).trans
      ((each l).2 b y)).trans_eq (by ring)
  have nn (b:ℕ):0≤fee b:=by
    apply mul_nonneg (mul_nonneg gainNN mass)
    exact Finset.sum_nonneg fun l _=>mul_nonneg (pp l b).le (pow_nonneg lNN _)
  refine ⟨reg,bounded,?_⟩
  intro step hs
  simpa only [siteOffset_grid] using frozen_gaussian_grid (rate/4) (by linarith) N₁ poly reg fee nn bounded
    ((step:ℝ)/d) (div_pos step.property hd) ((div_le_one hd).mpr hs) (d⁻¹ • z)


theorem ReachedGaussianTarget.paid_frozen_offset_taylor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    ∀z∈K,∀k≤J,∀y:Model,z-d•y∈K →
      (v:ℝ)^k*‖frozenSlotTrack G.law₀ Fcut k z y d-
        materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d‖≤
        (d/(v:ℝ))^(q+1)*capPrice*Real.exp (-(rate/8)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice
  letI:=G.law₀_finite
  let allowed:=physical_band_radius P band
  have hprice:0<groundParameterPrice rate value positive ν allowed.1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν allowed.1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by
    dsimp only [B]
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (mul_pos (by positivity) hprice) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _))
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have fits:K⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have prices:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early ν allowed.1
    test slot N₀ (q+1) v one densityFee jointFee Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) density joint
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  have radius:d^ν=h₀^P.β:=(allowed.2.2 h₀ hh).1
  intro z hz k hk y hy
  have point:=frozen_slot_taylor_on_centers G ν allowed.1 allowed.2.1 a row c (E₀.buffer i.val).1 W
    rate positive test slot k q v one B bpos (fun θ hθ s hs u hu yy l hl=>
      prices (θ,(s,u)) ⟨hθ,abs_le.mp (hs.trans W.one),hu⟩ yy l (hl.trans (Nat.add_le_add_right hk _)))
    d ⟨dd,bought⟩ z hz y hy
  simpa only [radius,Fcut,capPrice,F] using point


/-- Outside the true elected ball every frozen offset derivative of
the cutoff vanishes, including derivatives of the cutoff itself. -/
private theorem frozenSlotTrack_zero_outside {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
    [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
    (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (A:GrowingPrimaryMenu (Fin 1) (Ω×(ℝ×Model)) n) (test:Fin n)
    (slot:(Model×Model)⊕Option Model) (k:ℕ) (z y:Model) (d ρ:ℝ)
    (miss:ρ•y∉tsupport A.cutoff) :
    frozenSlotTrack μ (cutTranslatedPacketSlot A slot ρ) k z y d=0 := by
  rw [frozenSlotTrack_eq μ compact _ (cutTranslatedPacketSlot_regular A test slot ρ)]
  have «near»:∀ᶠ t:Model in 𝓝 y,ρ•t∉tsupport A.cutoff:=
    (continuous_id.const_smul ρ).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport A.cutoff).isOpen_compl.mem_nhds (show (ρ • id) y ∈ (tsupport A.cutoff)ᶜ from miss))
  have germ:(fun u:Model=>∫θ:Kθ,cutTranslatedPacketSlot A slot ρ ((θ.val,(d,z-d•y)),u) ∂μ)=ᶠ[𝓝 y]
      (fun _=>0):=by
    filter_upwards [«near»] with u hu
    simp only [show (fun θ:Kθ=>cutTranslatedPacketSlot A slot ρ ((θ.val,(d,z-d•y)),u)) = fun _ => 0 from
      funext (fun _=>cutTranslatedPacketSlot_off A test slot hu),integral_zero]
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  simp


theorem ReachedGaussianTarget.paid_frozen_offset_global (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    (d≤(v:ℝ)) → ∀z∈closedBall c (w/2),∀k≤J,
      let actual:=fun y:Model=>frozenSlotTrack G.law₀ Fcut k z y d
      let poly:=fun y:Model=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d
      let large:=max 1 densityFee*G.law₀.real univ*∑l:Fin (q+1),
        (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose*(max 1 jointFee)^l.val
      let escape:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
      let radiusPrice:=(d/(v:ℝ))^(q+1)*(capPrice+large*escape)
      (∀y:Model,z-d•y∉K→ actual y=0 ∧ 1≤‖d^ν • y‖) ∧
        (∀y:Model,‖(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2)) ∧
        ‖∫y:Model,(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*∫y:Model,Real.exp (-(rate/8)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice small z hz k hk actual poly large escape radiusPrice
  letI:=G.law₀_finite
  let W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  have posν:0<ν:=(physical_band_radius P band).1
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have bought:=((E₀.admitsBand_iff R order P band hh i a).mp bandAdmitted).1
  have hw:= (E₀.buffer i.val).1
  have hzK:z∈K:=closedBall_subset_closedBall (half_le_self hw.le) hz
  have radius:d^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have wr:0≤(v:ℝ)^k:=pow_nonneg v.property.le _
  let factor:=(d/(v:ℝ))^(q+1)
  have fn:0≤factor:=pow_nonneg (div_nonneg dd.le v.property.le) _
  have largeNN:0≤large:=by
    dsimp only [large]
    have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    apply mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) mass)
    apply Finset.sum_nonneg
    intro l _
    exact mul_nonneg (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose_spec.1.le
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have escNN:0≤escape:=by dsimp only [escape]; positivity
  have bpos:0<B:=by
    have price:0<groundParameterPrice rate value positive ν posν test slot N₀ (q+1):=
      (ground_parameter_slot_prices rate value positive ν posν test slot N₀ (q+1)).choose_spec.1
    dsimp only [B];positivity
  have capNN:0≤capPrice:=by
    have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
    dsimp only [capPrice]; positivity
  have smaller:q≤N₀:=by dsimp [N₀];omega
  have reduceJoint:∀S⊆packet.window,packet.JointCoefficientPrice q v S jointFee:=by
    intro S sub label size original same l
    have h:=joint S sub label size original same l
    exact ⟨h.1,fun j hj=>h.2 j (hj.trans smaller)⟩
  have reduceDensity:WeightedJetBound q v Z row.density densityFee:=
    ⟨density.1,fun l hl=>density.2 l (hl.trans smaller)⟩
  have polynomial:=H₁.frozen_material_polynomial_grid R E₀ order j C i a cut rate value positive early
    test slot q k 0 v one densityFee jointFee reduceDensity reduceJoint z hzK d dd small
  have zero (y:Model) (out:z-d•y∉K):actual y=0 ∧ 1≤‖d^ν • y‖:=by
    have escape:materialCutoffBound G a<‖d^ν • y‖:=lt_of_not_ge (fun hit:‖d^ν • y‖≤materialCutoffBound G a=>
      out (W.track d ⟨dd,bought⟩ z hz y hit d ⟨dd.le,le_rfl⟩))
    have missing:d^ν • y∉tsupport (G.menu a).cutoff:=fun hy=>(not_le_of_gt escape) (materialCutoffBound_support G a _ hy)
    refine ⟨?_,(materialCutoffBound_one G a).trans escape.le⟩
    exact frozenSlotTrack_zero_outside G.law₀ G.compactAngle (originalPositionMenu G a row) test slot k z y d
      (h₀^P.β) (by change (h₀^P.β) • y ∉ tsupport (G.menu a).cutoff; simpa only [←radius] using missing)
  have total (y:Model):‖(v:ℝ)^k • (actual y-poly y)‖≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2):=by
    rw [norm_smul,Real.norm_of_nonneg wr]
    by_cases inside:z-d•y∈K
    · have paid:=H₁.paid_frozen_offset_taylor R E₀ order j C i a cut P band rate value positive early
        test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted z hzK k hk y inside
      apply paid.trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg largeNN escNN)) fn) (Real.exp_pos _).le
    · have endpt:=zero y inside
      rw [endpt.1,zero_sub,norm_neg]
      have pb:‖poly y‖≤large*Real.exp (-(rate/4)*‖y‖^2):=by
        simpa only [norm_iteratedFDeriv_zero] using polynomial.2.1 0 y
      have decay:=escaping_power_gaussian ν posν (q+1) (show 0<rate/4 by linarith)
        ⟨dd,bought.trans W.one⟩ y endpt.2
      rw [show rate/4/2=rate/8 by ring] at decay
      have size:d≤d/(v:ℝ):=(le_div_iff₀ v.property).mpr (mul_le_of_le_one_right dd.le one)
      calc
        _≤large*Real.exp (-(rate/4)*‖y‖^2):=(mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le one)).trans pb
        _≤large*(d^(q+1)*(escape*Real.exp (-(rate/8)*‖y‖^2))):=mul_le_mul_of_nonneg_left decay largeNN
        _=d^(q+1)*(large*escape)*Real.exp (-(rate/8)*‖y‖^2):=by ring
        _≤radiusPrice*Real.exp (-(rate/8)*‖y‖^2):=by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul (pow_le_pow_left₀ dd.le size _) (le_add_of_nonneg_left capNN)
            (mul_nonneg largeNN escNN) fn
  refine ⟨zero,total,?_⟩
  have inte:Integrable (fun y:Model=>radiusPrice*Real.exp (-(rate/8)*‖y‖^2)):=
    (integrable_floor_gaussian n (div_pos positive (by norm_num : 0<(8:ℝ)))).const_mul _
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le inte (ae_of_all _ total)



/-- Compare a genuine compact site table to its center integral with
a Schwartz polynomial on the full translated lattice. Both errors use
the same Gaussian measure bound, including omitted integer sites. -/
private theorem original_slot_grid_join {B:Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (K:Set Model) (compact:IsCompact K) (step:{s:ℝ//0<s}) (d:ℝ) (z:Model) (hd:0<d) (fine:(step:ℝ)≤d)
    (rate:ℝ) (pos:0<rate) (actual poly:Model→B) (ca:Continuous actual) (cp:Continuous poly)
    (δ γ err:ℝ) (dpos:0≤δ) (gpos:0≤γ)
    (bounded:∀y,‖actual y-poly y‖≤δ*Real.exp (-rate*‖y‖^2))
    (polyBound:∀y,‖poly y‖≤γ*Real.exp (-rate*‖y‖^2))
    (outside:∀m:Fin n→ℤ,physicalLatticeSite (step:ℝ) m∉K→
      actual (siteOffset d z (physicalLatticeSite (step:ℝ) m))=0)
    (quadrature:‖(((step:ℝ)/d)^n) •
      (∑'m:Fin n→ℤ,poly (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-∫y:Model,poly y‖≤err) :
    let mass:=(exists_original_gaussian_grid_mass n rate pos).choose
    ‖(((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K compact step,
      actual (siteOffset d z (physicalLatticeSite (step:ℝ) m)))-∫y:Model,actual y‖≤
      δ*(mass+∫y:Model,Real.exp (-rate*‖y‖^2))+err := by
  classical
  intro mass
  let mesh:=((step:ℝ)/d)^n
  let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
  let φ:=fun y:Model=>Real.exp (-rate*‖y‖^2)
  let rest:=fun y:Model=>actual y-poly y
  let sold:=exists_original_gaussian_grid_mass n rate pos
  have bill:=sold.choose_spec.2 step d z hd fine
  have g:Summable (fun m=>φ (offset m)):=bill.1
  have gauss:=integrable_floor_gaussian n pos
  have ss {hat:Model→B} {D₁:ℝ} (bound:∀y,‖hat y‖≤D₁*φ y) :
      Summable (fun m=>hat (offset m)):=by
    have ns:Summable (fun m=>‖hat (offset m)‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>bound (offset m)) (g.mul_left D₁)
    exact ns.of_norm
  have ii {hat:Model→B} {D₁:ℝ} (ct:Continuous hat) (bound:∀y,‖hat y‖≤D₁*φ y) :
      Integrable hat:= (gauss.const_mul D₁).mono' ct.aestronglyMeasurable (ae_of_all _ bound)
  have ps:=ss polyBound
  have rs:=ss bounded
  have pi:=ii cp polyBound
  have ri:=ii (ca.sub cp) bounded
  have full (y:Model):rest y+poly y=actual y:=sub_add_cancel _ _
  have rnorm:Summable (fun m=>‖rest (offset m)‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>bounded (offset m)) (g.mul_left δ)
  have massRest:‖mesh • (∑'m,rest (offset m))‖≤δ*mass:=by
    have nn:0≤mesh:=pow_nonneg (div_nonneg step.property.le hd.le) _
    rw [norm_smul,Real.norm_of_nonneg nn]
    calc
      _≤mesh*(∑'m,‖rest (offset m)‖):=mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm rnorm) nn
      _≤mesh*(∑'m,δ*φ (offset m)):=mul_le_mul_of_nonneg_left
        (rnorm.tsum_le_tsum (fun m=>bounded (offset m)) (g.mul_left δ)) nn
      _=δ*(mesh*∑'m,φ (offset m)):=by rw [tsum_mul_left];ring
      _≤_:=mul_le_mul_of_nonneg_left bill.2.1 dpos
  have integralRest:‖∫y:Model,rest y‖≤δ*∫y:Model,φ y:=by
    simpa only [integral_const_mul] using norm_integral_le_of_norm_le (gauss.const_mul δ) (ae_of_all _ bounded)
  have truncate:(∑m∈physicalLatticeSites K compact step,actual (offset m))=
      (∑'m,rest (offset m))+(∑'m,poly (offset m)):=by
    rw [←rs.tsum_add ps]
    have hsum : (fun m => rest (offset m) + poly (offset m)) = fun m => actual (offset m) :=
      funext fun m => full (offset m)
    rw [hsum]
    exact (tsum_eq_sum (fun m hm=>outside m (fun h=>hm ((mem_physicalLatticeSites K compact step m).mpr h)))).symm
  have integ:(∫y:Model,actual y)=(∫y:Model,rest y)+∫y:Model,poly y:=by
    change Integrable rest volume at ri
    rw [←integral_add ri pi]
    simp_rw [full]
  change ‖mesh • (∑m∈physicalLatticeSites K compact step,actual (offset m))-_‖≤_
  rw [truncate,integ,smul_add]
  let a:=mesh • (∑'m,rest (offset m))
  let b:=mesh • (∑'m,poly (offset m))-(∫y:Model,poly y)
  let e:=∫y:Model,rest y
  rw [show mesh • (∑'m,rest (offset m))+mesh • (∑'m,poly (offset m))-
      ((∫y:Model,rest y)+∫y:Model,poly y)=a+b-e by dsimp [a,b,e];abel]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  exact (add_le_add (add_le_add massRest quadrature) integralRest).trans_eq (by dsimp [φ];ring)


theorem ReachedGaussianTarget.fixed_center_slot_lattice_error (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q Ngrid:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    (d≤(v:ℝ)) → ∀z∈closedBall c (w/2),∀k≤J,
      let actual:=fun y:Model=>frozenSlotTrack G.law₀ Fcut k z y d
      let poly:=fun y:Model=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d
      let large:=max 1 densityFee*G.law₀.real univ*∑l:Fin (q+1),
        (frozen_gaussian_width_coefficient rate value positive test slot l.val k 0).choose*(max 1 jointFee)^l.val
      let escape:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
      let radiusPrice:=(d/(v:ℝ))^(q+1)*(capPrice+large*escape)
      let fee:=fun b:ℕ=>max 1 densityFee*G.law₀.real univ*
        ∑l:Fin (q+1),(frozen_gaussian_width_coefficient rate value positive test slot l.val k b).choose*(max 1 jointFee)^l.val
      let κ:=(exists_translated_lattice_quadrature_bound_banach.{0} n Ngrid).choose
      let mass:=(exists_original_gaussian_grid_mass n (rate/8) (by positivity)).choose
      let cost:=κ*(∑l∈Finset.range (Ngrid+n+1+1),fee l)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2)
      let field:=fun (c₁ x':Model)=>∫θ:packet.commonBody,Fcut ((θ.val,(d,c₁)),siteOffset d x' c₁) ∂G.law₀
      ∀step:{s:ℝ//0<s},(step:ℝ)≤d →
        let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
        let jet:=fun c₁:Model=>iteratedFDeriv ℝ k (field c₁) z
        ‖((v:ℝ)*d)^k • ((((step:ℝ)/d)^n) • (∑m∈sites,jet (physicalLatticeSite (step:ℝ) m))-
            (d^n)⁻¹ • ∫c₁:Model,jet c₁)‖≤
          radiusPrice*(mass+∫y:Model,Real.exp (-(rate/8)*‖y‖^2))+((step:ℝ)/d)^Ngrid*cost := by
  classical
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K F Fcut capPrice small z hz k hk
    actual poly large escape radiusPrice fee κ mass cost field step fine sites jet
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hzK:z∈K:=closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) hz
  let mesh:=((step:ℝ)/d)^n
  let sc:=(v:ℝ)^k
  have scNN:0≤sc:=pow_nonneg v.property.le _
  have smallSC:sc≤1:=pow_le_one₀ v.property.le one
  let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
  have lower:q≤N₀:=by dsimp only [N₀];omega
  have reduce:∀S⊆packet.window,packet.JointCoefficientPrice q v S jointFee:=by
    intro S sub label size orig same l
    have a:=joint S sub label size orig same l
    exact ⟨a.1,fun j hj=>a.2 j (hj.trans lower)⟩
  have frozen:=H₁.frozen_material_polynomial_grid R E₀ order j C i a cut rate value positive early
    test slot q k Ngrid v one densityFee jointFee ⟨density.1,fun b hb=>density.2 b (hb.trans lower)⟩
    reduce z hzK d dd small
  have remainder:=H₁.paid_frozen_offset_global R E₀ order j C i a cut P band rate value positive early
    test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted small z hz k hk
  have out (m:Fin n→ℤ) (miss:physicalLatticeSite (step:ℝ) m∉K):sc • actual (offset m)=0:=by
    have hout : z - d • offset m ∉ K := by simpa only [offset,offset_original_site dd.ne'] using miss
    have hzero : actual (offset m) = 0 := (remainder.1 (offset m) hout).1
    rw [hzero,smul_zero]
  have rNN:0≤radiusPrice:=by
    have b₁:0≤radiusPrice*Real.exp (-(rate/8)*‖(0:Model)‖^2):=
      (norm_nonneg _).trans (remainder.2.1 0)
    simpa using b₁
  have fNN:0≤fee 0:=by
    dsimp only [fee]
    simpa using (norm_nonneg _).trans (frozen.2.1 0 0)
  have envelope (y:Model):‖sc • poly y‖≤fee 0*Real.exp (-(rate/8)*‖y‖^2):=by
    rw [norm_smul,Real.norm_of_nonneg scNN]
    apply (mul_le_of_le_one_left (norm_nonneg _) smallSC).trans
    apply (by simpa only [norm_iteratedFDeriv_zero] using frozen.2.1 0 y : ‖poly y‖≤_).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [positive]) (sq_nonneg _))) fNN
  have ca:Continuous actual:=by
    let F₀:=packetFrozenJet k Fcut
    have sf:=packetFrozenJet_smooth k (cutTranslatedPacketSlot_regular (originalPositionMenu G a row) test slot (h₀^P.β))
    let read:=fun q:((l:Fin packet.count)→NativeMarkSource 96 (packet.arity l))×Model=>
      F₀ ((q.1,(d,z-d•q.2)),q.2)
    have smooth:ContDiff ℝ ∞ read:=sf.comp (by fun_prop)
    letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
    exact (compact_param_integral_smooth G.law₀ (Subtype.val : packet.commonBody→_) continuous_subtype_val read smooth).continuous
  have grid:‖mesh • (∑'m:Fin n→ℤ,sc • poly (offset m))-∫y:Model,sc • poly y‖≤
      ((step:ℝ)/d)^Ngrid*cost:=by
    have hpolySumm : Summable (fun m:Fin n→ℤ=>poly (offset m)) := by
      have hg := (exists_original_gaussian_grid_mass n (rate/4) (div_pos positive (by norm_num))).choose_spec.2
        step d z dd fine
      have hnorm : Summable (fun m:Fin n→ℤ=>‖poly (offset m)‖) :=
        Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun m=>by
          simpa only [norm_iteratedFDeriv_zero] using frozen.2.1 0 (offset m)) (hg.1.mul_left (fee 0))
      exact hnorm.of_norm
    rw [hpolySumm.tsum_const_smul,integral_smul,smul_comm mesh sc,←smul_sub,norm_smul,Real.norm_of_nonneg scNN]
    apply (mul_le_of_le_one_left (norm_nonneg _) smallSC).trans
    apply (frozen.2.2 step fine).trans_eq
    dsimp [cost];ring
  have joined:=original_slot_grid_join K (isCompact_closedBall _ _) step d z dd fine
    (rate/8) (by positivity) (fun y=>sc • actual y) (fun y=>sc • poly y)
    ((continuous_const_smul sc).comp ca)
    ((continuous_const_smul sc).comp frozen.1.continuous) radiusPrice (fee 0) _ rNN fNN
    (fun y=>by rw [←smul_sub sc (actual y) (poly y)]; exact remainder.2.1 y) envelope out grid
  let H:=fun p₁:Model×Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,p₁.1)),p₁.2) ∂G.law₀
  let TJ:=frozenSiteTensor H k
  have fixed (c₁:Model):TJ (c₁,siteOffset d z c₁)=d^k • jet c₁:=
    (frozenSiteTensor_physical H ⟨d,dd⟩ k c₁ z).symm
  have shape (y:Model):actual y=shiftedBanachSource TJ d z y:=
    frozenSlotTrack_eq G.law₀ G.compactAngle Fcut (cutTranslatedPacketSlot_regular _ test slot _)
      k z y d
  have value (m:Fin n→ℤ):sc • actual (offset m)=((v:ℝ)*d)^k • jet (physicalLatticeSite (step:ℝ) m):=by
    rw [shape,shiftedBanachSource]
    dsimp only [offset]
    rw [offset_original_site dd.ne',fixed,smul_smul,mul_pow]
  have center:(∫y:Model,sc • actual y)=((v:ℝ)*d)^k • ((d^n)⁻¹ • ∫c₁:Model,jet c₁):=by
    rw [integral_smul]
    simp_rw [shape]
    rw [shiftedBanachSource_original_volume TJ dd z]
    simp_rw [fixed]
    rw [integral_smul,smul_comm ((d^n)⁻¹) (d^k),smul_smul,mul_pow]
  change ‖mesh • (∑m∈sites,sc • actual (offset m))-(∫y:Model,sc • actual y)‖≤_ at joined
  simp_rw [value] at joined
  rw [←Finset.smul_sum,smul_comm mesh (((v:ℝ)*d)^k),center,←smul_sub] at joined
  exact joined

theorem ReachedGaussianTarget.paid_frozen_lattice_taylor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (densityFee jointFee:ℝ) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 densityFee)*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    WeightedJetBound N₀ v Z row.density densityFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall c w
    let compact:IsCompact K:=isCompact_closedBall _ _
    let F:=translatedPacketSlot (originalPositionMenu G a row) slot
    let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a row) slot (h₀^P.β)
    let capPrice:=(1+G.law₀.real univ)*B*(1+((q+1).factorial:ℝ)*
      Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    let latticeCap:=(exists_original_physical_gaussian_lattice_mass n (rate/8)
      (div_pos positive (by norm_num : 0<(8:ℝ)))).choose
    ∀(step:{s:ℝ//0<s}), (step:ℝ)≤d → ∀z∈K,∀k≤J,
      let offset:=fun m:Fin n→ℤ=>siteOffset d z (physicalLatticeSite (step:ℝ) m)
      let read:=fun m:Fin n→ℤ=>d^k • iteratedFDeriv ℝ k
        (fun x':Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,physicalLatticeSite (step:ℝ) m)),
          siteOffset d x' (physicalLatticeSite (step:ℝ) m)) ∂G.law₀) z
      let frozen:=fun m:Fin n→ℤ=>materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z (offset m)) d
      ‖(((step:ℝ)/d)^n) • (∑m∈physicalLatticeSites K compact step,(v:ℝ)^k • (read m-frozen m))‖≤
        (d/(v:ℝ))^(q+1)*capPrice*latticeCap := by
  intro G packet row c w Z N₀ ν B density joint h₀ hh bandAdmitted d K compact F Fcut capPrice latticeCap
  letI:=G.law₀_finite
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have hprice:0<groundParameterPrice rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1)).choose_spec.1
  have bpos:0<B:=by dsimp only [B];positivity
  have angle:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have co:0≤capPrice:=by dsimp only [capPrice]; positivity
  let mass:=exists_original_physical_gaussian_lattice_mass n (rate/8)
    (div_pos positive (by norm_num : 0<(8:ℝ)))
  intro step hs z hz k hk offset read frozen
  apply original_physical_lattice_gaussian_sum_price (rate/8) latticeCap
    ((d/(v:ℝ))^(q+1)*capPrice) (mul_nonneg (pow_nonneg (div_nonneg dd.le v.property.le) _) co)
    K compact step d z dd (mass.choose_spec.2 K compact step d z dd hs)
  intro m hm
  let source:=physicalLatticeSite (step:ℝ) m
  have src:source∈K:=(mem_physicalLatticeSites K compact step m).mp hm
  have hrec:z-d•offset m=source:=offset_original_site dd.ne' z source
  have reg:ContDiff ℝ ∞ Fcut:=cutTranslatedPacketSlot_regular _ test slot _
  have atSite:frozenSlotTrack G.law₀ Fcut k z (offset m) d=read m:=by
    let sampled:=fun t₁:Model×Model=>∫θ:packet.commonBody,Fcut ((θ.val,(d,t₁.1)),t₁.2) ∂G.law₀
    calc
      _=frozenSiteTensor sampled k (source,offset m):=by
        simpa only [hrec,frozenSiteTensor,sampled] using
          (frozenSlotTrack_eq G.law₀ G.compactAngle Fcut reg k z (offset m) d)
      _=read m:=(frozenSiteTensor_physical sampled ⟨d,dd⟩ k source z).symm
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg v.property.le _),←atSite]
  exact H₁.paid_frozen_offset_taylor R E₀ order j C i a cut P band rate value positive early
    test slot J q v one densityFee jointFee density joint h₀ hh bandAdmitted z hz k hk (offset m) (hrec.symm ▸ src)


theorem ReachedGaussianTarget.paid_integrated_source_from_center (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (massCap weightFee jointFee:ℝ) (positiveCap:1≤massCap) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let w:=E₀.width i.val
    let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ closedBall c w)
    let N₀:=J+(q+1)
    let ν:=2*P.β/x
    let B:=(max 1 (massCap*weightFee))*((N₀.factorial:ℝ)*groundParameterPrice rate value positive ν
      (physical_band_radius P band).1 test slot N₀ (q+1)*(max 1 jointFee)^N₀)
    G.law₀.real univ≤massCap → (packet.density a:ℝ)≤massCap →
    WeightedJetBound N₀ v (closedBall c w) (H₁.densityRead R E₀ order j C i a) weightFee →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K jointFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a →
    let d:=Real.sqrt (h₀^x)
    let f:=fun z:Model=>(∫y:Model,movingCutAngularSlot G a row slot d (h₀^P.β) z y)-
      ∑l∈Finset.range (q+1),d^l*((l.factorial:ℝ)⁻¹*
        ∫y:Model,iteratedDeriv l (movingAngularSlot G a row slot z y) 0)
    ContDiffOn ℝ J f (ball c (w/2)) ∧ ∀z∈ball c (w/2),∀k≤J,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f z‖≤(d/(v:ℝ))^(q+1)*
        ((1+massCap)*B*materialTaylorOffsetFactor ν rate q)*
          ∫y:Model,Real.exp (-(rate/16)*‖y‖^2) := by
  intro G packet row c w Z N₀ ν B massBound densityBound weight joint h₀ hh bandAdmitted d f
  have weighted:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v (closedBall c w) weightFee weight
  have density:WeightedJetBound N₀ v Z row.density (massCap*weightFee):=
    ⟨mul_nonneg (zero_le_one.trans positiveCap) weight.1,fun k hk p hp=>
      (weighted.2 k hk p hp).trans (mul_le_mul_of_nonneg_right densityBound weight.1)⟩
  obtain ⟨regular,bd⟩:=H₁.paid_integrated_source R E₀ order j C i a cut P band rate value positive early
    test slot J q v one (massCap*weightFee) jointFee density joint h₀ hh bandAdmitted
  refine ⟨regular,?_⟩
  intro z hz k hk
  apply (bd z hz k hk).trans
  have pprice:0≤groundParameterPrice rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1):=
    (ground_parameter_slot_prices rate value positive ν (physical_band_radius P band).1 test slot N₀ (q+1)).choose_spec.1.le
  have bnn:0≤B:=by dsimp only [B]; positivity
  have fnn:0≤materialTaylorOffsetFactor ν rate q:=by dsimp only [materialTaylorOffsetFactor]; positivity
  have intnn:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl massBound) bnn) fnn)
    (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) v.property.le) _)) intnn



/-- The true Taylor row used to build the next shared tensor is paid at
the same center and with the same signed density. Each width derivative
uses one power of the purchased observation length, independently of
the number of spatial derivatives. -/
theorem ReachedGaussianTarget.paid_taylor_row (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (J l:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (O:Set Model) (openO:IsOpen O) (inside:O⊆(E₀.equation R i).domain)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let N₀:=J+l
    let B:=max 1 (mass*density)*((N₀.factorial:ℝ)*
      groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0*(max 1 joint)^N₀)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound N₀ v O (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice N₀ v K joint) →
    ContDiffOn ℝ J (originalMovingSlotCoefficient G a row slot l) O ∧
      WeightedJetBound J v O (originalMovingSlotCoefficient G a row slot l)
        (((1+mass)*B*Real.exp (1+1/rate)*∫y:Model,Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^l) := by
  intro G packet row N₀ B hMass hDensity weight raw
  let Z:=packet.commonBody ×ˢ (Icc (-1:ℝ) 1 ×ˢ O)
  have fits:O⊆row.compactCenters:=inside.trans
    (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  have actual:=H₁.coefficient_density_spatial_price R E₀ order j C i a N₀ v O density weight
  have dd:WeightedJetBound N₀ v Z row.density (mass*density):=
    ⟨mul_nonneg (zero_le_one.trans mpos) weight.1,fun k hk z hz=>
      (actual.2 k hk z hz).trans (mul_le_mul_of_nonneg_right hDensity weight.1)⟩
  have all:=H₁.paid_ground_slot R E₀ order j C i a cut rate value positive early (1/2) (by norm_num)
    test slot N₀ 0 v one (mass*density) joint Z
    (fun p hp=>⟨hp.1,abs_le.mpr hp.2.1,fits hp.2.2⟩) dd raw
  have core:0<groundParameterPrice rate value positive (1/2) (by norm_num) test slot N₀ 0:=
    (ground_parameter_slot_prices rate value positive (1/2) (by norm_num) test slot N₀ 0).choose_spec.1
  have bpos:0<B:=by dsimp only [B]; positivity
  have atWidth:=integrated_width_coefficient_price G a row test slot J l v one O openO rate B positive bpos
    (fun θ hθ z hz y k hk=>(all (θ,(0,z)) ⟨hθ,by norm_num,hz⟩ y k hk).1)
  have massTerm:0≤∫y:Model,Real.exp (-(rate/4)*‖y‖^2):=integral_nonneg fun _=>(Real.exp_pos _).le
  have greater:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hMass) bpos.le) (Real.exp_pos (1+1/rate)).le) massTerm)
    (pow_nonneg v.property.le l)
  exact ⟨atWidth.1,atWidth.2.1.trans greater,fun k hk z hz=>(atWidth.2.2 k hk z hz).trans greater⟩

/-- The actual elected partition supplies the four scaled product-rule
coefficients on the entire original ground domain. The scale inside the
differential factors remains the bump width even for a smaller observer. -/
theorem ReachedGaussianPartition.selected_mask_prices (i:↥E₀.labels)
    (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (within:(v:ℝ)≤w)
    (siteSmall:(site.scale:ℝ)≤1) (u₀ u₁:Model) (J:ℕ) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let α:=materialChartPart e (E₀.amplitude R i)
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let L:=max 1 (max ‖u₀‖ ‖u₁‖)
    ∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s)
      (L^2*(2^J*A*A)) := by
  intro e O α A L s
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have orig:O⊆CenteredGaussianMenu.sourceInterior site (owner i.val):=
    subset_closure.trans (R i.val).source
  obtain ⟨_,pr⟩:=E₀.physical_amplitude_observer R (w:ℝ) bumps siteSmall (J+1) (owner i.val) O orig
  have hon:EqOn α ((E₀.amplitude R i) ∘ (e.symm:Model→M)) e.target:=
    fun _ hz=>materialChartPart_on_target e (E₀.amplitude R i) hz
  have native:WeightedJetBound (J+1) w O α A:=by
    refine ⟨(pr i).1,?_⟩
    intro k hk z hz
    have h:e.target∈𝓝 z:=e.open_target.mem_nhds ((E₀.equation R i).inside hz)
    have «near»:α=ᶠ[𝓝 z] ((E₀.amplitude R i) ∘ (e.symm:Model→M)):=eventuallyEq_of_mem h hon
    rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds]
    exact (pr i).2 k hk z hz
  have smooth:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  have L1:1≤L:=le_max_left _ _
  have Lpos:0<L:=zero_lt_one.trans_le L1
  let b₀:=L⁻¹ • u₀
  let b₁:=L⁻¹ • u₁
  have unit (u:Model) (hu:‖u‖≤L):‖L⁻¹ • u‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos Lpos,←div_eq_inv_mul]
    exact (div_le_one Lpos).2 hu
  have b₀one:‖b₀‖≤1:=unit _ ((le_max_left _ _).trans (le_max_right _ _))
  have b₁one:‖b₁‖≤1:=unit _ ((le_max_right _ _).trans (le_max_right _ _))
  have input:=scaledMaterialMaskWeight_price α openO smooth.contDiffOn Subset.rfl w J native b₀ b₁ b₀one b₁one s
  let normField:=fun z=>scaledMaterialMaskWeights α (w:ℝ) b₀ b₁ z s
  have price:=weighted_jet_scale_comparison normField O w v J input (le_refl (1:ℝ))
    (by simpa only [one_mul] using within)
  have hprice:WeightedJetBound J v O normField (2^J*A*A):=by simpa only [one_pow,one_mul] using price
  have regular:ContDiffOn ℝ ∞ normField O:=
    scaledMaterialMaskWeights_smooth α openO smooth.contDiffOn w b₀ b₁ s
  have eqn:scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s=(fun z=>L^(maskedCutDerivativeCount s) • normField z):=by
    funext z
    fin_cases s <;> simp [normField,scaledMaskedMultiplier,maskedMomentMultiplier,maskedCutDerivativeCount,
      scaledMaterialMaskWeights,b₀,b₁,map_smul,smul_eq_mul] <;> field_simp [Lpos.ne'] <;> ring
  have amplified:=weighted_jet_fixed_scalar normField openO regular Subset.rfl v J hprice (L^(maskedCutDerivativeCount s))
  have less:|L^(maskedCutDerivativeCount s)| *(2^J*A*A)≤L^2*(2^J*A*A):=by
    rw [abs_of_nonneg (pow_nonneg Lpos.le _)]
    apply mul_le_mul_of_nonneg_right _ hprice.1
    apply pow_le_pow_right₀ L1
    fin_cases s <;> decide
  rw [eqn]
  exact ⟨amplified.1.trans less,fun k hk z hz=>(amplified.2 k hk z hz).trans less⟩

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
