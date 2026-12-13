import CriticalEmbedding.Feedback.SignedGridReturn

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]
open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
section FailedRadialRoom
open Installation.PolarGap
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
variable [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → X}
    {e : Pos} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → Y} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → Key → X → ℝ) (wave₀ : L → Key → ℝ)
local notation "roomSite" => physicalMixedSite atlas geometry centers e small (chosen.block failed.stage)
  g Fout smooth μ hμ hμ₁ failed.stage P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
section TransitionPrice
section RegisteredCoreCost
open GlobalEmbedding.Upgrade
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {laws : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
      (laws (owner x)) (body (owner x)) r x)
    (E₀ : ReachedGaussianPartition R)
section UniformCore

section SignedColumnScale

open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

variable (H₁ : ReachedGaussianTarget R E₀)

/-- All tests use the physical point in M, even on chart overlaps. -/
def ReachedGaussianTarget.registeredVanish (U : Set M) : Prop :=
  ∀ o : L, ∀ z ∈ (site.chart o).target, (site.chart o).symm z ∈ U →
    chartTensorField (site.chart o) H₁.tensorField.val z = 0

theorem ReachedGaussianTarget.registered_density_off (order : ℕ) (U : Set M)
    (off : H₁.registeredVanish R E₀ U) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    {z : X} (hz : z ∈ (E₀.equation R i).domain) (live : (site.chart (owner i.val)).symm z ∈ U) :
    H₁.densityRead R E₀ order 1 0 i a z = 0 := by
  have hr := H₁.same i hz
  rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
    off (owner i.val) z ((E₀.equation R i).inside hz) live,map_zero] at hr
  simp only [ReachedGaussianTarget.densityRead,
    SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,Nat.one_ne_zero,
    ite_false,zero_mul,zero_add,hr,map_zero]

set_option maxHeartbeats 8000000 in
/-- For each fixed offset the moving center remains in the open zero
set for small width. The neighborhood may depend on the offset. No
uniform radius or interchange of integration and differentiation enters. -/
theorem ReachedGaussianTarget.registered_moving_off (order : ℕ) (U : Set M)
    (op : IsOpen U) (off : H₁.registeredVanish R E₀ U)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (test : Fin n)
    (slot : (X × X) ⊕ Option X) (k : ℕ) {z : X}
    (hz : z ∈ (E₀.equation R i).domain) (live : (site.chart (owner i.val)).symm z ∈ U) :
    originalMovingSlotCoefficient (E₀.gaussian R order i) a
      (H₁.coefficient R E₀ order 1 0 i a) slot k z = 0 := by
  let G := E₀.gaussian R order i
  let e := site.chart (owner i.val)
  let N := E₀.equation R i
  let coeff := H₁.coefficient R E₀ order 1 0 i a
  let menu := H₁.registeredSignedMenu R E₀ order i a
  have nearZ : ∀ᶠ x in 𝓝 z, x ∈ N.domain ∧ e.symm x ∈ U :=
    by
      filter_upwards [N.openDomain.mem_nhds hz,
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (N.inside hz))).preimage_mem_nhds
          (op.mem_nhds live)] with x hx hx'
      exact ⟨hx,hx'⟩
  have gone (y : X) : movingAngularSlot G a coeff slot z y =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
    have atZero : Tendsto (fun d : ℝ => z-d • y) (𝓝 0) (𝓝 z) := by
      simpa using ((show Continuous (fun d : ℝ => z-d • y) by fun_prop).tendsto 0)
    filter_upwards [atZero.eventually nearZ] with d hd
    change (∫ θ : (R i.val).packet.commonBody,
      translatedPacketSlot menu slot ((θ.val,(d,z-d • y)),y) ∂G.law₀) = 0
    have point (θ : (R i.val).packet.commonBody) :
        translatedPacketSlot menu slot ((θ.val,(d,z-d • y)),y) = 0 := by
      have weight : (menu.mark (θ.val,(d,z-d • y))).weight = 0 := by
        change (H₁.coefficient R E₀ order 1 0 i a).density (θ.val,(d,z-d • y)) *
          (coeff.raw (θ.val,(d,z-d • y))).weight = 0
        rw [H₁.coefficient_unit_density R E₀ order 1 0 i a,
          H₁.registered_density_off R E₀ order U off i a hd.1 hd.2,zero_mul,zero_mul]
      cases slot with
      | inl pair =>
        simp only [translatedPacketSlot,GrowingPrimaryMenu.fullSlot,PolynomialMark.cutSlot,weight,zero_mul]
      | inr dir =>
        cases dir with
        | none => simp only [translatedPacketSlot,positionMassRead,positionMassDensity,weight,zero_mul]
        | some v =>
          rw [translatedPacketSlot,positionMassRead_some menu (G.menu a).plateau test]
          simp only [weight,zero_mul]
    simp only [point,integral_zero]
  have zero (y : X) : iteratedDeriv k (movingAngularSlot G a coeff slot z y) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv,((gone y).iteratedFDeriv ℝ k).eq_of_nhds,
      iteratedFDeriv_fun_zero] <;> rfl
  change (k.factorial:ℝ)⁻¹*(∫ y : X, iteratedDeriv k (movingAngularSlot G a coeff slot z y) 0) = 0
  simp only [zero,integral_zero,mul_zero]

theorem signedChartSlots {F G : ChartForm X}
    (same : ∀ i j, F (nativeSlotBasis n i) (nativeSlotBasis n j) =
      G (nativeSlotBasis n i) (nativeSlotBasis n j)) : F = G := by
  have line (i : Fin n) : F (nativeSlotBasis n i) = G (nativeSlotBasis n i) := by
    have h : (F (nativeSlotBasis n i)).toLinearMap = (G (nativeSlotBasis n i)).toLinearMap :=
      (nativeSlotBasis n).ext (fun j => same i j)
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v
  have h : F.toLinearMap = G.toLinearMap := (nativeSlotBasis n).ext line
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v

set_option maxHeartbeats 10000000 in
theorem ReachedGaussianTarget.registered_contribution_off (order : ℕ) (U : Set M)
    (op : IsOpen U) (off : H₁.registeredVanish R E₀ U) (k : ℕ)
    (i : ↥E₀.labels) (o : L) (z : X) (hz : z ∈ (site.chart o).target)
    (dead : (site.chart o).symm z ∈ U) :
    chartTensorField (site.chart o) (H₁.contribution R E₀ order 1 k 0 i).val z = 0 := by
  let x := (site.chart o).symm z
  by_cases live : x ∈ tsupport (E₀.amplitude R i)
  · let e := site.chart (owner i.val)
    let back := (e : M → X) ∘ ((site.chart o).symm : X → M)
    have hp : x ∈ tsupport (E₀.part i : M → ℝ) := by
      rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
    have loc := E₀.subordinate i hp
    have same : e.symm (back z) = x := e.left_inv loc.1
    have room : back z ∈ (E₀.equation R i).domain := ((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
        (ball_subset_closedBall loc.2))).1
    have atRoom : e.symm (back z) ∈ U := by rw [same]; exact dead
    have vanish : H₁.localPrimary R E₀ order 1 k 0 i (back z) = 0 := by
      rw [← H₁.own_tensor_chart R E₀ order 1 k 0 i (e.map_source loc.1)]
      apply signedChartSlots
      intro a b
      let G := E₀.gaussian R order i
      let α := materialChartPart e (E₀.amplitude R i)
      let coeff := H₁.coefficient R E₀ order 1 0 i
      have key := (material_table_masked_coefficient G (E₀.energy R order i) coeff α a b
        (H₁.thick R E₀ order 1 0 i) k ⟨back z,room⟩).trans
          (H₁.contribution_slot R E₀ order 1 k 0 i ⟨back z,room⟩ a b).symm
      apply key.symm.trans
      change (∑ l, originalMaskedCoefficient G l (coeff l) α
        (nativeSlotBasis n a) (nativeSlotBasis n b) k (back z)) = 0
      apply Finset.sum_eq_zero
      intro l _
      unfold originalMaskedCoefficient
      apply Finset.sum_eq_zero
      intro s _
      split
      · rw [H₁.registered_moving_off R E₀ order U op off i l a _ _ room atRoom,mul_zero]
      · rfl
    have pull := materialPatchTensor_observed e (site.chart o) (signedObserverAtlas (site:=site) _)
      (signedObserverAtlas (site:=site) _) (H₁.localPrimary R E₀ order 1 k 0 i)
      (H₁.localPrimary_symmetric R E₀ order 1 k 0 i) hz loc.1
    change chartTensorField _ (materialPatchTensor e _ _).val _ = _
    rw [pull]
    change (H₁.localPrimary R E₀ order 1 k 0 i (back z)).bilinearComp
      (fderiv ℝ back z) (fderiv ℝ back z) = _
    rw [vanish] <;> ext u v <;> rfl
  · exact (H₁.observer_off_amplitude R E₀ order 1 k 0 i o z hz live).eq_of_nhds

theorem ReachedGaussianTarget.registered_stage_off (order : ℕ) (U : Set M)
    (op : IsOpen U) (off : H₁.registeredVanish R E₀ U) (k : ℕ) :
    (H₁.registeredSignedStage R E₀ order k).registeredVanish R E₀ U := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rwa [H₁.registered_signed_zero R E₀ order]
    | succ k =>
      intro o z hz hu
      rw [H₁.registered_signed_succ R E₀ order k,gaugeTensorSumChart]
      rw [neg_one_smul,neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j _
      rw [ReachedGaussianTarget.totalCoefficient,gaugeTensorSumChart,one_smul]
      apply Finset.sum_eq_zero
      intro i _
      exact (H₁.registeredSignedStage R E₀ order (k+1-(j.val+1))).registered_contribution_off
        R E₀ order U op (ih _ (by omega)) (j.val+1) i o z hz hu

theorem ReachedGaussianPartition.registered_live_closed (step d : Pos) (β : ℝ)
    (j : E₀.registeredSheetIndex R step) :
    IsClosed {x | E₀.registeredFeedbackLive R step d β x j} := by
  let i := j.1
  let e := site.chart (owner i.val)
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
  intro x hx
  change ¬ E₀.registeredFeedbackLive R step d β x j at hx
  by_cases hit : x ∈ tsupport (E₀.amplitude R i)
  · have mem : x ∈ tsupport (E₀.part i : M → ℝ) := by
      rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
    have ce : ContinuousAt (e : M → X) x :=
      e.continuousOn.continuousAt (e.open_source.mem_nhds (E₀.subordinate i mem).1)
    have bad : ¬ ∀ k, |(e x - c) k| ≤ (d:ℝ)*(3/site.amplitude^β) := fun h => hx ⟨hit,h⟩
    obtain ⟨k,hk⟩ := not_forall.mp bad
    have cf : ContinuousAt (fun y => |(e y - c) k|) x := by
      have co : Continuous (fun v : X => |(v-c) k|) := by fun_prop
      exact co.continuousAt.comp ce
    filter_upwards [cf.eventually (Ioi_mem_nhds (lt_of_not_ge hk))] with y hy
    exact fun h => not_le.mpr hy (h.2 k)
  · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hit] with y hy
    exact fun h => hy h.1

/-- The same off-sheet test already paid for the actual unweighted
angular positions implies vanishing of the column, including on overlaps. -/
theorem ReachedGaussianPartition.registered_column_off (step d : Pos) (β : ℝ)
    (j : E₀.registeredSheetIndex R step)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (F G : GlobalSamplingPrimary Θ n M)
    (zero : ∀ o : L, ∀ z ∈ (site.chart o).target,
      ¬ E₀.registeredFeedbackLive R step d β ((site.chart o).symm z) j →
      ∀ a : Fin Q.count, registeredGaugeSlotLoad F G (Q.point a) (site.chart o) z d ≤ 0) :
    (E₀.registeredSignedColumn R Q F G).registeredVanish R E₀
      {x | ¬ E₀.registeredFeedbackLive R step d β x j} := by
  intro o z hz gone
  rw [E₀.registered_signed_column_read R Q F G,Pi.sub_apply]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply (Q.registered_sheet_error G F (site.chart o) z).trans
  apply Finset.sum_nonpos
  intro a _
  apply mul_nonpos_of_nonneg_of_nonpos (Q.positive a).le
  have h := zero o z hz gone a
  rw [registeredGaugeSlotLoad,div_le_iff₀ (pow_pos d.property _),zero_mul] at h
  exact h

set_option maxHeartbeats 9000000 in
/-- A placed field cannot create a new active sheet. The leading table
and the metric row inverse both kill zero at zero broad offset. -/
theorem ReachedGaussianTarget.registered_normal_support (order : ℕ)
    (K : Set M) (closed : IsClosed K) (off : H₁.registeredVanish R E₀ Kᶜ)
    (P : ↥E₀.labels → QuarticMeanField n M)
    (germs : E₀.PlacedMaterialGerms R order 1 0 H₁.tensorField P)
    (i : ↥E₀.labels) (support : tsupport (P i).field ⊆ tsupport (E₀.amplitude R i)) :
    tsupport (P i).field ⊆ K := by
  apply closure_minimal _ closed
  intro x hx
  by_contra dead
  have active := support (subset_tsupport (P i).field hx)
  rw [((E₀.amplitude_data R).1 i).2.2.1] at active
  have loc := E₀.subordinate i active
  let e := site.chart (owner i.val)
  let N := E₀.equation R i
  let A := E₀.cover R i
  let tab := E₀.table R order i
  let z := e x
  have back : e.symm z = x := e.left_inv loc.1
  have room : z ∈ N.domain := ((E₀.buffer i.val).2
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
      (ball_subset_closedBall loc.2))).1
  let H := fun y : N.domain => N.readGlobalMeanTensor H₁.tensorField y.val
  have read : H ⟨z,room⟩ = 0 := by
    change N.readGlobalMeanTensor H₁.tensorField z = 0
    rw [N.readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply,
      off (owner i.val) z (N.inside room) (by rw [back]; exact dead),map_zero]
  have delta : N.materialMeanDifference A tab H₁.tensorField 0 0 z = 0 := by
    rw [NormalMeanChart.materialMeanDifference,dif_pos room]
    change tab.operator 0 (constructedMeanGrade A H 0 tab.operator 0).2 ⟨z,room⟩ -
      (constructedMeanGrade A H 0 tab.operator 0).1 ⟨z,room⟩ = 0
    have initial := constructedMeanGrade_initial A H 0 tab.operator
    rw [initial.1,initial.2,tab.operator_zero]
    simp [leadingMeanField,fitMeanField,PhysicalMeanCover.leading,PhysicalMeanCover.selected,
      PhysicalMeanMenu.fullMean,PhysicalMeanMenu.intensity,PhysicalMeanMenu.gramCoefficient,read]
  have eq := (germs i z room).eq_of_nhds
  change (P i).field (e.symm z) = N.frame z ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    ((-1/2 : ℝ) • metricRowCoefficient (N.metric z) (N.row z)
      (-(E₀.part i (e.symm z) • N.materialMeanDifference A tab H₁.tensorField 0 0 z)))) at eq
  rw [back,delta,smul_zero,neg_zero] at eq
  have zr : metricRowCoefficient (N.metric z) (N.row z) (0 : StrongDual ℝ S) = 0 := by
    ext v
    rfl
  rw [zr,smul_zero,map_zero,map_zero] at eq
  exact hx eq

#print axioms ReachedGaussianTarget.registered_stage_off
#print axioms ReachedGaussianTarget.registered_normal_support

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianTarget.registered_signed_native (order p J : ℕ)
    (P : ↥E₀.labels → QuarticMeanField n M)
    (germ : E₀.PlacedMaterialGerms R order 1 0 H₁.tensorField P)
    (i:↥E₀.labels) (j:Fin (p+1)) (w:{s:ℝ//0<s})
    (width:Pos) (within:(w:ℝ)≤width) (bumps:E₀.PhysicalBumps R width) (siteSmall:(site.scale:ℝ)≤1)
    (B K Dₜ Dₙ:ℝ) (hK:0≤K)
    (row:WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.row B)
    (fr:WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.frame 2)
    (full:∀z∈(R i.val).active,FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z)) :
    let N:=E₀.equation R i
    let T:=H₁
    let gain:=(w:ℝ)^j.val
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let Q:=(2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ+‖integerFeedbackStressRead tensor‖*Dₙ
    let Rcol:=fun l:Fin h=>‖physicalNormalColumnRead tensor l‖*B
    let lower:=(1+‖materialEntryDecode tensor‖*K)⁻¹
    let Kgeo:=normalMeanGeometryPrice n J lower (∑l,Rcol l) 2
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.chartRead i z) Dₜ →
    WeightedJetBound (J+1) w N.domain (fun z=>gain • T.localPrimary R E₀ order 1 0 0 i z) Dₙ →
    (∀z∈N.domain,‖(P i).field ((site.chart (owner i.val)).symm z)‖≤
      K*Q/(w:ℝ)^j.val) ∧
    ForcingJet J w N.domain N.domain
      (fderiv ℝ ((P i).field ∘ ((site.chart (owner i.val)).symm:X→M)))
      ((Kgeo*(‖normalMeanStressReader tensor‖*Q))/(w:ℝ)^(j.val+1)) := by
  intro N T gain amp Q Rcol lower Kgeo target localPaid
  let «D»:=E₀.collarEquation R i
  have stressD:«D».stress=tensor:=(R i.val).tensor_eq
  have stressN:N.stress=tensor:=(R i.val).tensor_eq
  have invD (z) (hz):FullMetricRowJetPrice («D».metric z) 0 K («D».row z):=by
    change FullMetricRowJetPrice ((R i.val).normal.metric z) 0 K ((R i.val).normal.row z)
    rw [(R i.val).metric_eq]
    exact full z hz
  obtain ⟨pos,shape,classBound,rows,frame⟩:=actual_normal_nb09_fields «D» J 0 w B 2 K hK row fr invD
  simp only [stressD] at pos classBound rows
  have paid:=T.scaled_placed_forcing_price R E₀ order 1 (J+1) 0 gain i width w within bumps siteSmall Dₜ Dₙ target localPaid
  let force:=fun z:X=>-(E₀.part i ((site.chart (owner i.val)).symm z) •
    N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T.tensorField 0 0 z)
  change ForcingJet (J+1) w N.domain N.domain (fun z=>gain • force z)
    ((2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ+‖integerFeedbackStressRead N.stress‖*Dₙ) at paid
  rw [stressN] at paid
  have valueAt (z:X) (hz:z∈N.domain) :
      ‖(P i).field ((site.chart (owner i.val)).symm z)‖≤
        (K*Q)/(w:ℝ)^j.val := by
    let A:=metricRowRightInverse (N.metric z) (N.row z)
    have ai:‖A‖≤K:=(invD z hz).2.2.1
    have nf:‖N.frame z‖≤2:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using fr.2 0 (Nat.zero_le _) z hz
    have gp:0<gain:=pow_pos w.property _
    have fq:‖force z‖≤Q/gain:=by
      apply (le_div_iff₀ gp).2
      rw [mul_comm]
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,norm_smul,Real.norm_eq_abs,abs_of_pos gp] using
        paid.budget.2.2 0 (Nat.zero_le _) z hz
    have non:0≤Q/gain:=(norm_nonneg (force z)).trans fq
    have pair:‖(force z).comp A‖≤(Q/gain)*K :=
      ((force z).opNorm_comp_le A).trans (mul_le_mul fq ai (norm_nonneg _) non)
    let c:=(-1/2:ℝ) • (force z).comp A
    let sharp:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
    have cm:‖sharp c‖≤(1/2:ℝ)*((Q/gain)*K) := by
      rw [sharp.norm_map]
      change ‖(-1/2:ℝ) • (force z).comp A‖≤_
      rw [norm_smul,show ‖(-1/2:ℝ)‖=1/2 by norm_num]
      exact mul_le_mul_of_nonneg_left pair (by norm_num)
    have same:=(germ i z hz).eq_of_nhds
    change (P i).field ((site.chart (owner i.val)).symm z)=N.frame z (sharp c) at same
    rw [same]
    calc
      _≤‖N.frame z‖*‖sharp c‖:=(N.frame z).le_opNorm _
      _≤2*((1/2:ℝ)*((Q/gain)*K)):=mul_le_mul nf cm (norm_nonneg _) (by norm_num)
      _=_:=by dsimp only [gain]; ring
  refine ⟨valueAt,?_⟩
  have rawJet:=T.placed_native_from_scaled R E₀ order 1 J 0 gain (pow_pos w.property _) i w
    (P) (germ)
    (‖bilinearEntries n‖*∑l,Rcol l) lower 2 Q Rcol pos shape classBound rows frame paid
  change ForcingJet J w N.domain N.domain _
    ((Kgeo*(‖normalMeanStressReader N.stress‖*(gain⁻¹*Q)))/(w:ℝ)) at rawJet
  rw [stressN] at rawJet
  have eqPrice:((Kgeo*(‖normalMeanStressReader tensor‖*(gain⁻¹*Q)))/(w:ℝ))=
      Kgeo*(‖normalMeanStressReader tensor‖*Q)/(w:ℝ)^(j.val+1) := by
    dsimp only [gain]
    rw [pow_succ]
    field_simp [w.property.ne'] <;> ring
  rwa [eqPrice] at rawJet


theorem signedNormalJets {I : Type*} [Fintype I] (V : I → QuarticMeanField n M)
    (a : I → ℝ) (o : L) (z : X) (hz : z ∈ site.obs o) (t : ℕ) :
    let e := site.chart o
    let W := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (a j) (V j))
    iteratedFDeriv ℝ (t+1) (W.field ∘ (e.symm : X → M)) z =
      ∑ j, a j • iteratedFDeriv ℝ (t+1) ((V j).field ∘ (e.symm : X → M)) z := by
  intro e W
  let f := fun j => (V j).field ∘ (e.symm : X → M)
  let Y₀ := fun j => fun y => a j • f j y
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have reg (j : I) : ContDiffAt ℝ (t+1:ℕ) (f j) z :=
    (((V j).smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (signedObserverAtlas (site:=site) o) target)).contDiffAt).of_le (by simp)
  have eq : W.field ∘ (e.symm : X → M) = ∑ j, Y₀ j := by
    funext y
    simp only [W,finiteNormalMean,registeredSignedMeanScale,Function.comp_apply,
      Finset.sum_apply,Pi.smul_apply,Y₀,f]
  rw [eq,iteratedFDeriv_sum_apply (fun j _ => (reg j).const_smul (a j))]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [Y₀]
  rw [iteratedFDeriv_const_smul_apply' (reg j)]

private theorem signedGradeZero (V : ↥E₀.labels → QuarticMeanField n M)
    (o : L) (z : X) (hz : z ∈ site.obs o) (t : ℕ)
    (off : ∀ i, (site.chart o).symm z ∉ tsupport (V i).field) :
    iteratedFDeriv ℝ (t+1)
      ((finiteNormalMean Finset.univ V).field ∘ ((site.chart o).symm : X → M)) z = 0 := by
  have eq := signedNormalJets (site:=site) V (fun _ => 1) o z hz t
  have same (i) : registeredSignedMeanScale 1 (V i) = V i := by
    unfold registeredSignedMeanScale
    cases V i
    simp
  simpa only [same,fun i => placedNormalMean_zero_off site (V i) o z hz (off i) t,
    smul_zero,Finset.sum_const_zero] using eq

set_option maxHeartbeats 15000000 in
/-- At the original short scale no geometric series is needed. The
power d^m exactly pays the m derivative losses, leaving one 1/d for
the velocity. Inactive columns vanish in every grade. -/
theorem ReachedGaussianPartition.registered_signed_column_price
    (order q J : ℕ) (step d w : Pos) (β : ℝ) (one : (d:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (j : E₀.registeredSheetIndex R step) (seed : ReachedGaussianTarget R E₀)
    (off : seed.registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d β x j})
    (P : Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ m i, tsupport (P m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ m, E₀.PlacedMaterialGerms R order 1 0
      (seed.registeredSignedStage R E₀ order m.val).tensorField (P m))
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m)
    (native : ∀ m i, ForcingJet J d (E₀.equation R i).domain (E₀.equation R i).domain
      (fderiv ℝ ((P m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
      (K m / (d:ℝ)^(m.val+1)))
    (o : L) (z : X) (hz : z ∈ site.obs o) (t : ℕ) (ht : t ≤ J) :
    let e := site.chart o
    let V := fun m => finiteNormalMean Finset.univ (P m)
    let W := finiteNormalMean Finset.univ (fun m : Fin (q+1) => registeredSignedMeanScale ((d:ℝ)^m.val) (V m))
    let price := ((physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ) / (d:ℝ)) *
      ∑ m, K m
    (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (W.field ∘ (e.symm : X → M)) z‖ ≤
      if E₀.registeredFeedbackLive R step d β (e.symm z) j then price else 0 := by
  classical
  intro e V W price
  let K₀ := {x | E₀.registeredFeedbackLive R step d β x j}
  have cl : IsClosed K₀ := E₀.registered_live_closed R step d β j
  have eq := signedNormalJets (site:=site) V (fun m => (d:ℝ)^m.val) o z hz t
  change iteratedFDeriv ℝ (t+1) (W.field ∘ (e.symm : X → M)) z = _ at eq
  rw [eq]
  by_cases live : E₀.registeredFeedbackLive R step d β (e.symm z) j
  · rw [if_pos live]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg d.property.le t)).trans
    dsimp only [price]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have unit := E₀.placed_observed_grade R J d w one bumps (P m) (K m/(d:ℝ)^(m.val+1))
      (div_nonneg (nn m) (pow_nonneg d.property.le _)) (supp m) (native m) o z hz t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _),mul_left_comm]
    refine (mul_le_mul_of_nonneg_left unit (pow_nonneg d.property.le m.val)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by field_simp [d.property.ne'] <;> ring)
  · have zero (m : Fin (q+1)) : iteratedFDeriv ℝ (t+1)
        ((V m).field ∘ (e.symm : X → M)) z = 0 := by
      apply signedGradeZero (site:=site) (R:=R) (E₀:=E₀) (P m) o z hz t
      intro i hi
      have dead := seed.registered_stage_off R E₀ order K₀ᶜ cl.isOpen_compl off m.val
      exact live ((seed.registeredSignedStage R E₀ order m.val).registered_normal_support
        R E₀ order K₀ cl dead (P m) (germs m) i (supp m i) hi)
    simp only [if_neg live,zero,smul_zero,Finset.sum_const_zero,norm_zero,mul_zero,le_refl]

set_option maxHeartbeats 16000000 in
/-- Price the combined normal actually used in registered_signed_upgrade,
with the same simultaneous gains. The number of columns enters only
through the already counted active centers in the observer's own band. -/
theorem ReachedGaussianPartition.registered_signed_normal_total
    (order q J : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (one : (d:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (P : E₀.registeredSheetIndex R step → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ j m, E₀.PlacedMaterialGerms R order 1 0
      ((seed j).registeredSignedStage R E₀ order m.val).tensorField (P j m))
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m)
    (native : ∀ j m i, ForcingJet J d (E₀.equation R i).domain (E₀.equation R i).domain
      (fderiv ℝ ((P j m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
      (K m / (d:ℝ)^(m.val+1)))
    (u : E₀.registeredSheetIndex R step → ℝ) {η : ℝ} (small : η < 1/2)
    (pos : ∀ i, 0 < u i) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (o : L) (z : X) (hz : z ∈ site.obs o) (t : ℕ) (ht : t ≤ J) :
    let e := site.chart o
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
    let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    let price := ((physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ) / (d:ℝ)) *
      ∑ m, K m
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (combined.field ∘ (e.symm : X → M)) z‖ ≤
      active * price / (1-η) := by
  classical
  intro e normal combined price active
  let live := E₀.registeredFeedbackLive R step d par.β (e.symm z)
  let I₀ := E₀.registeredSheetIndex R step
  let V := fun j : I₀ => iteratedFDeriv ℝ (t+1) ((normal j).field ∘ (e.symm : X → M)) z
  let cost := fun j : I₀ => if live j then price else 0
  have cap (j : I₀) : ‖(d:ℝ)^t • V j‖ ≤ cost j := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _)]
    exact E₀.registered_signed_column_price R order q J step d w par.β one bumps j (seed j)
      (off j) (P j) (supp j) (germs j) K nn (native j) o z hz t ht
  have low : η < 1 := by linarith
  have paid := cubature_error_of_relative_gain (fun _ => 1) u low pos
    (fun j => by simpa only [mul_one] using close j) (fun j => (d:ℝ)^t • V j) cost cap
  have bound : (∑ j : I₀, (1:ℝ) * cost j) ≤ active * price := by
    have nonneg : 0 ≤ price :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (normalMeanChartPrice site J).2)
        d.property.le) (Finset.sum_nonneg fun m _ => nn m)
    have count₀ : ((Finset.univ.filter live).card : ℝ) ≤ active :=
      E₀.registered_feedback_count R par count w bumps sheets step d spacing (e.symm z)
    simp only [one_mul,cost,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count₀ nonneg
  have eq := signedNormalJets (site:=site) normal u o z hz t
  change iteratedFDeriv ℝ (t+1) (combined.field ∘ (e.symm : X → M)) z = ∑ j, u j • V j at eq
  rw [eq,← abs_of_pos (pow_pos d.property t),← Real.norm_eq_abs,← norm_smul,Finset.smul_sum]
  simp_rw [smul_comm ((d:ℝ)^t)]
  exact paid.trans (div_le_div_of_nonneg_right bound (sub_pos.mpr low).le)

#print axioms ReachedGaussianTarget.registered_signed_native
#print axioms ReachedGaussianPartition.registered_signed_normal_total


set_option maxHeartbeats 10000000 in
/-- Absolute row at a physical site at the native short scale. Every
higher grade uses the original live test and the same center. -/
theorem ReachedGaussianPartition.registered_signed_live_row
    (order q : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m)
    (i : E₀.registeredSheetIndex R step) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun l : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R l.1 step)).symm l.2
    let c := fun l : I₀ => physicalLatticeSite (step:ℝ) (loc l).2.val
    let point := (site.chart (owner i.1.val)).symm (c i)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (l : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 l.1 (loc l).1 (c l)
    let read := E₀.actualResponse R order i.1 (loc i).1 (c i)
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    (∀ j, E₀.registeredFeedbackLive R step d par.β point j → ∀ m : Fin (q+1),
      ‖(d:ℝ)^m.val • (Hⱼ j m.val).chartRead i.1 (c i)‖ ≤ (d:ℝ)^2 * K m) →
    ∑ j, |registeredSignedResponse q d density i j| ≤ active * (‖read‖ * (d:ℝ)^2 * ∑ m, K m) := by
  classical
  intro I₀ loc c point Hⱼ density read active bound
  have room : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  let live := E₀.registeredFeedbackLive R step d par.β point
  let fee := ‖read‖ * (d:ℝ)^2 * ∑ m, K m
  have each (j : I₀) : |registeredSignedResponse q d density i j| ≤ if live j then fee else 0 := by
    by_cases hit : live j
    · rw [if_pos hit,registeredSignedResponse,abs_neg]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      dsimp only [fee]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro m _
      have term : density j m.val i = read ((Hⱼ j m.val).chartRead i.1 (c i)) := by
        simp only [density,read,ReachedGaussianTarget.densityRead,
          SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,Nat.one_ne_zero,ite_false,
          zero_mul,zero_add,ReachedGaussianPartition.actualResponse]
      rw [term,← Real.norm_eq_abs,mul_assoc]
      have bill := (read.le_opNorm ((d:ℝ)^m.val • (Hⱼ j m.val).chartRead i.1 (c i))).trans
        (mul_le_mul_of_nonneg_left (bound j hit m) (norm_nonneg read))
      simpa only [map_smul,smul_eq_mul] using bill
    · let Z := {x | E₀.registeredFeedbackLive R step d par.β x j}
      have dead (m : ℕ) : density j m i = 0 :=
        (Hⱼ j m).registered_density_off R E₀ order Zᶜ
          ((seed j).registered_stage_off R E₀ order Zᶜ
            (E₀.registered_live_closed R step d par.β j).isOpen_compl (off j) m) i.1 (loc i).1 room hit
      simp only [if_neg hit,registeredSignedResponse,dead,mul_zero,Finset.sum_const_zero,
        neg_zero,abs_zero,le_refl]
  refine (Finset.sum_le_sum (fun j _ => each j)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (E₀.registered_feedback_count R par count w bumps sheets step d spacing point)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun m _ => nn m))

#print axioms ReachedGaussianPartition.registered_signed_live_row
#print axioms registered_signed_live_scale

end SignedColumnScale

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
