import CriticalEmbedding.Coefficients.NativeReachedBandAdmission

/-!
# Admitted Positive Band Observation Remainders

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

/-- All spatial observer jets of the full finite positive positions
are compared to the intrinsic shared Taylor stages at the supplied amplitude. -/
theorem ReachedGaussianPartition.admitted_positive_band_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→
      (∀i a z,z∈K i→0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z)→
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K J q
  obtain ⟨B,positive,receipt⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  refine ⟨B,positive,?_⟩
  intro h₀ hh hd adm strength i b₀ b₁ O diff
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n b₀
  let v:=nativeSlotBasis n b₁
  let α:=E₀.amplitude R i
  let e:=site.chart (owner i.val)
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
  let term (j:Fin (p+1)) (a:Fin (R i.val).packet.count):=bandHermitianMean (G i) P band a (coeff j a) α sm u v d
  let target:=fun z:Model=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (q+4+1),d^l*
    chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
  let approximate:=fun z:Model=>(∑j:Fin (p+1),d^j.val*∑a,term j a z)-target z
  have same:EqOn diff approximate O:=by
    intro z hz
    change (∑a,E₀.positiveBandMean R order p C P band i a u v d z)-target z=_
    apply congrArg (·-target z)
    calc
      _ = ∑a,∑j:Fin (p+1),d^j.val*term j a z:=Finset.sum_congr rfl (fun a _=>
        (E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (adm i a)
          (strength i a) z hz u v b₀).2)
      _ = _:=by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have paid:=receipt h₀ hh hd adm i b₀ b₁
  refine ⟨paid.1.congr same,?_⟩
  intro z hz k hk
  have germ:diff=ᶠ[𝓝 z] approximate:=eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid.2 z hz k hk




/-- Price both finite geometric tests. The same price serves both bands
and every Taylor stage in these fixed material rooms. -/

private def ReachedGaussianPartition.bandRoomPrice (order:ℕ)
    (key:Σi:↥E₀.labels,Fin (R i.val).packet.count) : ℝ :=
  let G:=E₀.gaussian R order key.1
  max (((G.plan key.2).tube.cap)⁻¹) ((2*materialCutoffBound G key.2)/(E₀.width key.1.val))

private def ReachedGaussianPartition.finiteBandPrices (order:ℕ) : Finset ℝ :=
  insert 1 (Finset.univ.image (E₀.bandRoomPrice R order))

def ReachedGaussianPartition.bandGeometryPrice (order:ℕ) : ℝ :=
  (E₀.finiteBandPrices R order).max' ⟨1,Finset.mem_insert_self _ _⟩

theorem ReachedGaussianPartition.bandGeometryPrice_le {order:ℕ} {budget:ℝ} (one:1≤budget)
    (caps:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (((E₀.gaussian R order i).plan a).tube.cap)⁻¹≤budget)
    (offsets:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (2*materialCutoffBound (E₀.gaussian R order i) a)/(E₀.width i.val)≤budget) :
    E₀.bandGeometryPrice R order≤budget := by
  apply Finset.max'_le
  intro cost has
  change cost∈insert 1 (Finset.univ.image (E₀.bandRoomPrice R order)) at has
  rcases Finset.mem_insert.mp has with h|h
  · rcases h with rfl
    exact one
  · obtain ⟨⟨i,a⟩,_,rfl⟩:=Finset.mem_image.mp h
    exact max_le (caps i a) (offsets i a)

theorem ReachedGaussianPartition.bandGeometryPrice_spec (order:ℕ) :
    0<E₀.bandGeometryPrice R order ∧ ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      let G:=E₀.gaussian R order i
      ((G.plan a).tube.cap)⁻¹≤E₀.bandGeometryPrice R order ∧
        (2*materialCutoffBound G a)/(E₀.width i.val)≤E₀.bandGeometryPrice R order := by
  classical
  let total:=E₀.finiteBandPrices R order
  have low:1≤E₀.bandGeometryPrice R order:=Finset.le_max' total 1 (Finset.mem_insert_self _ _)
  refine ⟨zero_lt_one.trans_le low,?_⟩
  intro i a G
  let key:Σj:↥E₀.labels,Fin (R j.val).packet.count:=⟨i,a⟩
  have h:E₀.bandRoomPrice R order key≤E₀.bandGeometryPrice R order:=
    Finset.le_max' total _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ key)))
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩


/-- On the chosen finite partition the two geometric costs are at most
eight divided by the originally supplied source radius. All angular
labels share that estimate independently of their number. -/
theorem ReachedGaussianPartition.band_geometry_on_original_balls (order:ℕ)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,Metric.closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val)) :
    let G:=E₀.gaussian R order
    ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      ((G i).plan a).tube.cap=(R i.val).radius/8 ∧
      materialCutoffBound (G i) a≤2 ∧
      (2*materialCutoffBound (G i) a)/(E₀.width i.val)≤8/(R i.val).radius := by
  intro G i a
  let room:=R i.val
  have tube:=room.ground.plan_tube_cap (site:=site) (i:=owner i.val) room.positive room.source (collars i) a
  have cut:materialCutoffBound (G i) a≤2:=by
    apply materialCutoffBound_le (G i) a (by norm_num)
    intro v hv
    have full:=room.ground.cutSupport hv
    simpa only [Metric.mem_closedBall,dist_zero_right] using full
  refine ⟨tube,cut,?_⟩
  have w:E₀.width i.val=room.radius/2:=congrFun kept i.val
  rw [w]
  apply (div_le_div_iff₀ (half_pos room.positive) room.positive).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cut room.positive.le]

/-- In an enlarged feedback room of radius at least
`b * h^(x/2-β-extra) / 4`, the original source threshold pays
`h^extra` once. The estimate is evaluated at the amplitude already
belonging to the state. -/
theorem ReachedGaussianPartition.admitsBand_on_feedback_balls (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀ b extra:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (hb:0<b) (he:0<extra) (paid:h₀≤fixedSourceThreshold 32 extra b)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (roomFloor:∀i:↥E₀.labels,b*h₀^(x/2-P.β-extra)/4≤(R i.val).radius) :
    Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  have threshold:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) he hb
  have hOne:h₀≤1:=paid.trans threshold.2.1.le
  have cash:h₀^extra*32≤b:=by
    simpa only [one_mul,pow_one] using threshold.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have flight:0<x/2-P.β:=by have :=P.growing_radius_exponent band; linarith
  have eqPow:h₀^(x/2-P.β-extra)*h₀^extra=h₀^(x/2-P.β):=by
    rw [←Real.rpow_add hh]
    congr 1
    ring
  have small:Real.sqrt (h₀^x)≤h₀^(x/2-P.β):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    linarith only [P.beta_pos]
  have done:=small.trans (Real.rpow_le_one hh.le hOne flight.le)
  refine ⟨done,?_⟩
  intro i a
  have radius:8*h₀^(x/2-P.β)≤(R i.val).radius:=by
    have price:=mul_le_mul_of_nonneg_left cash (Real.rpow_nonneg hh.le (x/2-P.β-extra))
    rw [←mul_assoc,eqPow] at price
    nlinarith only [price,roomFloor i]
  obtain ⟨tube,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept collars i a
  have native:h₀^(x/2-P.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by rw [tube]; linarith only [radius]
  have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg hh.le (x/2-P.β))
  have width:=congrFun kept i.val
  refine ⟨done,small.trans native,native,?_⟩
  rw [width]
  nlinarith only [offset,radius]

/-- A single original fixed-source threshold suffices for both physical
widths. A previously purchased upper bound may be used in place of the
attained price. -/
theorem ReachedGaussianPartition.admitsBand_of_fixed_threshold (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {budget h₀:ℝ} (hh:0<h₀)
    (upper:E₀.bandGeometryPrice R order≤budget)
    (paid:h₀≤fixedSourceThreshold budget (blockExponent stage/2-P.β) 1) :
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
      Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  let gain:=blockExponent stage/2-P.β
  have pos:0<gain:=by
    have gap:=P.growing_radius_exponent (Or.inl rfl:blockExponent stage=blockExponent stage ∨ blockExponent stage=blockExponent stage+2*P.β)
    dsimp [gain]
    linarith
  obtain ⟨cost,prices⟩:=E₀.bandGeometryPrice_spec R order
  have spec:=fixedSourceThreshold_spec (cost.le.trans upper) pos (by norm_num:0<(1:ℝ))
  have hOne:h₀≤1:=paid.trans spec.2.1.le
  have cash:h₀^gain*budget≤1:=by
    simpa only [one_mul,pow_one] using spec.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl budget (cost.le.trans upper) le_rfl
  intro x band
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have rootEq:Real.sqrt (h₀^x)=h₀^(x/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have dsmall:Real.sqrt (h₀^x)≤h₀^gain:=by
    rw [rootEq]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    dsimp [gain]
    linarith only [expo,P.beta_pos]
  have dOne:=dsmall.trans (Real.rpow_le_one hh.le hOne pos.le)
  have rs:h₀^(x/2-P.β)≤h₀^gain:=
    Real.rpow_le_rpow_of_exponent_ge hh hOne (by dsimp [gain]; linarith only [expo])
  refine ⟨dOne,?_⟩
  intro i a
  let G:=E₀.gaussian R order i
  let tube:=(G.plan a).tube.cap
  let L:=materialCutoffBound G a
  let width:=E₀.width i.val
  have ht:0<tube:=(G.plan a).tube.positive
  have hw:0<width:=(E₀.buffer i.val).1
  have nonneg:0≤h₀^gain:=Real.rpow_nonneg hh.le _
  have scale:h₀^gain≤tube:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).1.trans upper) nonneg).trans cash)
    change h₀^gain*tube⁻¹≤1 at h
    rw [←div_eq_mul_inv] at h
    simpa only [one_mul] using (div_le_iff₀ ht).mp h
  have collar:h₀^gain*L≤width/2:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).2.trans upper) nonneg).trans cash)
    change h₀^gain*(2*L/width)≤1 at h
    rw [←mul_div_assoc] at h
    have value:=(div_le_iff₀ hw).mp h
    nlinarith only [value]
  exact ⟨dOne,dsmall.trans scale,rs.trans scale,
    (mul_le_mul_of_nonneg_right rs (zero_le_one.trans (materialCutoffBound_one G a))).trans collar⟩

/-- Original positions from both bands at the given amplitude, with all
observer derivatives and the shared material Taylor coefficients.
The two purchases are made for the installation geometry and for the
positive solved density on the same finite bodies. -/
theorem ReachedGaussianPartition.fixed_source_positive_band_remainder (order p stage J q:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∃B>0,∀(loss prior:Fin p→ℝ) (m L₀ s budget h₀:ℝ),0<m→0<L₀→0<s→0<h₀→(∀j,0≤prior j)→
      (∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2)→
      (∀i a (z:(E₀.equation R i).domain),z.val∈K i→ m≤(stages 0).intensities R E₀ 0 C i z
        ((G i).labels z a).1 ((G i).labels z a).2)→
      (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀)→
      (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤prior j*h₀^(-loss j))→
      E₀.bandGeometryPrice R order≤budget→
      h₀≤min (fixedSourceThreshold budget (blockExponent stage/2-P.β) 1)
        (fixedSourceThreshold (L₀*∑j,prior j) s (m/2))→
      ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β,
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G stages K
  obtain ⟨lo,lpos,low⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inl rfl) J q
  obtain ⟨hi,hpos,high⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inr rfl) J q
  refine ⟨max lo hi,lpos.trans_le (le_max_left _ _),?_⟩
  intro loss prior m L₀ s budget h₀ hm hL hs hh nn gap leading response history geometry entry x band
  obtain ⟨done,adm⟩:=E₀.admitsBand_of_fixed_threshold R order P hh geometry (entry.trans (min_le_left _ _)) x band
  have paid:=E₀.positive_at_fixed_source_threshold R order p stage C P loss prior hm hL hs hh nn gap leading
    response history (entry.trans (min_le_right _ _)) x band
  have strength (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model) (hz:z∈K i):
      0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z:=by
    let center:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
    have lower:=paid (Real.sqrt (h₀^x)) ⟨Real.sqrt_nonneg _,le_rfl⟩ i a center hz
    rw [E₀.actualStrength_eq R order p C i a _ center]
    exact (half_pos hm).le.trans lower
  intro i p₀ p₁ O diff
  rcases band with ex|ex
  · subst x
    obtain ⟨reg,bd⟩:=low h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.le _))⟩
  · subst x
    obtain ⟨reg,bd⟩:=high h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hh.le _))⟩

/-- Finitely many genuine labels have a common positive cap. This
specialization recovers the qualitative interfaces from the fixed
width estimates, including when the set of material rooms is empty. -/
private theorem ReachedGaussianPartition.common_admitted_band (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let ν:=2*P.β/x
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i a,E₀.admitsBand R order P x h₀ i a := by
  classical
  intro G ν Q
  let cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=
    min (materialTrackCap (E₀.width i.val) (materialCutoffBound (G i) a) ν) ((Q i).plan a).cap
  have pos (i:↥E₀.labels) (a:Fin (R i.val).packet.count):0<cap i a:=
    lt_min (materialTrackCap_positive (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one (G i) a)))
      ((Q i).plan a).positive
  have allCaps:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<cap i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  have pos₀ : ∀ᶠ d:ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hδ,all⟩:=(pos₀.and allCaps).exists
  let η:=min 1 δ
  have below (i:↥E₀.labels) (a:Fin (R i.val).packet.count):η≤cap i a:=(min_le_right _ _).trans (all i a).le
  refine ⟨η,lt_min one_pos hδ,min_le_left _ _,fun i a=>(below i a).trans (min_le_right _ _),?_⟩
  intro h₀ hh hd i a
  exact (E₀.admitsBand_iff R order P band hh i a).mpr (le_min_iff.mp (hd.trans (below i a)))

/-- Every retained room, Taylor stage and native matrix entry uses one
physical width. The estimate compares the integrated, amplitude-weighted
positions with the intrinsic tensor fields from the same global recursion.
The observation order is chosen after the common positive width threshold. -/
theorem ReachedGaussianPartition.sharedTargets_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) (2*P.β/x)
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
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
  intro G stages coeff Q
  obtain ⟨η,positive,one,plans,admitted⟩:=E₀.common_admitted_band R order P band
  refine ⟨η,positive,one,plans,?_⟩
  intro J q
  obtain ⟨B,hB,price⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans one) (admitted h₀ hh hd)⟩


/-- The signed stage integrals used in the Taylor proof equal the
mean of one physically placed position pair, weighted by the square
root of the total positive intensity. On the offset support the
translated center lies in the original collar and the positive part
equals the original solved intensity there. -/
theorem ReachedGaussianPartition.positiveBandMean_eq (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤(Q.plan a).cap ∧ ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→ z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin (p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  intro G stages K Q
  obtain ⟨η,hη,_,native,admitted⟩:=E₀.common_admitted_band R order P band
  exact ⟨η,hη,native i a,fun h₀ hh hd=>E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (admitted h₀ hh hd i a)⟩


/-- The solved positive amplitudes have the full observer Taylor
estimate once the original zeroth density is positive on the actual
collars. Equality with the signed calculation is established on an
open room before taking any spatial derivative. -/
theorem ReachedGaussianPartition.positive_band_observation_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃η>0,η≤1 ∧ ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K initial
  obtain ⟨v,hv,one,_,admitted⟩:=E₀.common_admitted_band R order P band
  obtain ⟨w,hw,_,_,funded⟩:=E₀.sharedTargets_positive_of_initial R order C initial p
  refine ⟨min v w,lt_min hv hw,(min_le_left _ _).trans one,?_⟩
  intro J q
  obtain ⟨B,pos,price⟩:=E₀.admitted_positive_band_remainder R order p C P band J q
  refine ⟨B,pos,?_⟩
  intro h₀ hh hd
  let d:=Real.sqrt (h₀^x)
  apply price h₀ hh (hd.trans ((min_le_left _ _).trans one)) (admitted h₀ hh (hd.trans (min_le_left _ _)))
  intro i a z hz
  let ξ:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
  rw [E₀.actualStrength_eq R order p C i a d ξ]
  exact (funded d ⟨Real.sqrt_nonneg _,hd.trans (min_le_right _ _)⟩ i a ξ hz).le

end ReachedPhysicalCoefficients

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
