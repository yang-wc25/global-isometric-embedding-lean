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

section NormalizedColumns

open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

private theorem normalizedColumnRead {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) :
    chartTensorField ob (materialTensorSum ((d:ℝ)^2)⁻¹ (fun _ : Fin 1 =>
      registeredGaugeDelta (Q.signedColumnTensor F) (Q.signedColumnTensor G))).val =
      ((d:ℝ)^2)⁻¹ • (Q.diagonal F ob - Q.diagonal G ob) := by
  funext y
  simp only [gaugeTensorSumChart,Fin.sum_univ_one,signedColumnRead,Pi.smul_apply]

/-- Normalize before entering the coefficient recursion. No signed
coefficient price at a small input is divided by d² after the fact. -/
def ReachedGaussianPartition.registeredNormalizedColumn {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M) :
    ReachedGaussianTarget R E₀ :=
  E₀.readTarget R (materialTensorSum ((d:ℝ)^2)⁻¹ (fun _ : Fin 1 =>
    registeredGaugeDelta (Q.signedColumnTensor F) (Q.signedColumnTensor G))) (by
      intro ob atlas
      rw [normalizedColumnRead]
      exact ((Q.diagonal_smooth F ob atlas).sub (Q.diagonal_smooth G ob atlas)).const_smul _)

theorem ReachedGaussianPartition.registered_normalized_read
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) :
    chartTensorField ob (E₀.registeredNormalizedColumn R d Q F G).tensorField.val =
      ((d:ℝ)^2)⁻¹ • (Q.diagonal F ob - Q.diagonal G ob) := normalizedColumnRead d Q F G ob

theorem ReachedGaussianPartition.registered_normalized_off (step d : Pos) (β : ℝ)
    (j : E₀.registeredSheetIndex R step)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (F G : GlobalSamplingPrimary Θ n M)
    (zero : ∀ o : L, ∀ z ∈ (site.chart o).target,
      ¬ E₀.registeredFeedbackLive R step d β ((site.chart o).symm z) j →
      ∀ a : Fin Q.count, registeredGaugeSlotLoad F G (Q.point a) (site.chart o) z d ≤ 0) :
    (E₀.registeredNormalizedColumn R d Q F G).registeredVanish R E₀
      {x | ¬ E₀.registeredFeedbackLive R step d β x j} := by
  intro o z hz gone
  have h := E₀.registered_column_off R step d β j Q F G zero o z hz gone
  rw [E₀.registered_signed_column_read R Q F G] at h
  rw [E₀.registered_normalized_read R d Q F G,Pi.smul_apply,h,smul_zero]

set_option maxHeartbeats 8000000 in
/-- Angular masses are taken exactly once. The measured d² in each
Gram difference is removed before the table, including for derivatives. -/
theorem ReachedGaussianPartition.registered_normalized_start
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (d : Pos) (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (i : ↥E₀.labels) (J : ℕ) (fee : Fin Q.count → ℝ) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let seed := E₀.registeredNormalizedColumn R d Q F G
    let diff := fun a => F.chartMean e (Q.point a) - G.chartMean e (Q.point a)
    (∀ a, ForcingJet J d N.domain N.domain (diff a) ((d:ℝ)^2 * fee a)) →
    ForcingJet J d N.domain N.domain (seed.chartRead i)
      (‖integerFeedbackStressRead N.stress‖ * ∑ a, Q.weight a * fee a) := by
  intro N e seed diff jet
  have each (a : Fin Q.count) : ForcingJet J d N.domain N.domain
      (Q.weight a • (((d:ℝ)^2)⁻¹ • diff a)) (Q.weight a * fee a) := by
    have scaled := ForcingJet.scale N.openDomain (Subset.rfl : N.domain ⊆ N.domain)
      ((d:ℝ)^2)⁻¹ (jet a)
    rw [abs_of_pos (inv_pos.mpr (pow_pos d.property _)),inv_mul_cancel_left₀ (pow_ne_zero _ d.property.ne')]
      at scaled
    simpa only [abs_of_pos (Q.positive a)] using
      ForcingJet.scale N.openDomain (Subset.rfl : N.domain ⊆ N.domain) (Q.weight a) scaled
  have total := ForcingJet.sum N.openDomain (Subset.rfl : N.domain ⊆ N.domain) Finset.univ
    (fun a => Q.weight a • (((d:ℝ)^2)⁻¹ • diff a)) (fun a => Q.weight a * fee a) (fun a _ => each a)
  refine ForcingJet.congr N.openDomain Subset.rfl
    (ForcingJet.linear N.openDomain Subset.rfl (integerFeedbackStressRead N.stress) total) ?_
  intro z hz
  rw [seed.same i hz,N.readGlobalMeanTensor_eq_fixedStressRead,Function.comp_apply]
  dsimp only [seed]
  rw [E₀.registered_normalized_read R d Q F G e,Pi.smul_apply,Pi.sub_apply]
  apply congrArg (integerFeedbackStressRead N.stress)
  simp only [OriginalAngularAtoms.diagonal_eq_read,OriginalAngularAtoms.read,
    ← Finset.sum_sub_distrib,← smul_sub,Finset.smul_sum,Pi.smul_apply,diff,Pi.sub_apply]
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

private theorem normalizedFeedback {I : Type*} [Fintype I] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (p : ℕ) (d a : ℝ) (ha : a ≠ 0)
    (density : I → ℕ → I → ℝ) (B u : I → ℝ) (prior measured normal : I → V)
    (poly : I → ℕ → V)
    (feedback : (∑ j, u j • measured j) = (∑ j, prior j) +
      ∑ j, u j • (measured j - prior j -
        ∑ i, (a * registeredSignedResponse p d density i j / B i) • prior i))
    (placement : ∀ j, a⁻¹ • (prior j - measured j) - normal j =
      ∑ m : Fin (p+1), d^m.val • poly j m.val) :
    ((∑ j, u j • measured j) - ∑ j, prior j) + a • (∑ j, u j • normal j) =
      a • ∑ j, u j • ∑ m : Fin (p+1), d^m.val •
        ((∑ i, (density j m.val i / B i) • prior i) - poly j m.val) := by
  let actual := fun j m i => a * density j m i
  have entry (i j : I) : registeredSignedResponse p d actual i j =
      a * registeredSignedResponse p d density i j := by
    simp only [registeredSignedResponse,actual,mul_neg,Finset.mul_sum]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _
  have exact₀ (j : I) : prior j - measured j - a • normal j =
      ∑ m : Fin (p+1), d^m.val • (a • poly j m.val) := by
    have eq := congrArg (fun v : V => a • v) (placement j)
    change a • (a⁻¹ • (prior j - measured j) - normal j) = a • ∑ m : Fin (p+1), d^m.val • poly j m.val at eq
    rw [smul_sub,smul_inv_smul₀ ha,Finset.smul_sum] at eq
    exact eq.trans (Finset.sum_congr rfl fun m _ => smul_comm _ _ _)
  have law := signedFeedbackIdentity p d actual B u prior measured (fun j => a • normal j)
    (fun j m => a • poly j m) (by simpa only [entry] using feedback) exact₀
  have swap (b : ℝ) (v : V) : a • (b • v) = b • (a • v) := smul_comm a b v
  have scaled (j : I) (m : ℕ) :
      (∑ i, (actual j m i / B i) • prior i) - a • poly j m =
      a • ((∑ i, (density j m i / B i) • prior i) - poly j m) := by
    simp only [actual,mul_div_assoc,smul_sub,Finset.smul_sum,smul_smul]
  simp_rw [scaled] at law
  simp only [Finset.smul_sum,swap]
  exact law


set_option maxHeartbeats 40000000 in
/-- Use the actual frozen positions and the same unweighted primary for each
column. All Taylor coefficients see the normalized seed. Only the original
physical feedback and the combined normal carry the extra width square. -/
theorem ReachedGaussianPartition.registered_normalized_upgrade (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (K : Fin (q+1) → ℝ) (nn : ∀ m, 0 ≤ K m)
    {η : ℝ} (small : η < 1/2) :
    let width : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let d := (width:ℝ)
    let a := d^2
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let seed := fun j : I₀ => E₀.registeredNormalizedColumn R width (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let response := fun i j => a * registeredSignedResponse q d density i j
    let read := fun i : I₀ => E₀.actualResponse R order i.1 (loc i).1 (c i)
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    (step:ℝ) = d*site.amplitude^par.β →
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a d z.val) →
    (∀ j : I₀, ∀ o : L, ∀ z ∈ (site.chart o).target,
      ¬ E₀.registeredFeedbackLive R step width par.β ((site.chart o).symm z) j →
      ∀ l : Fin (atoms j.1 j.2).count, registeredGaugeSlotLoad (frozen j.1 j.2) (prim j.1 j.2)
        ((atoms j.1 j.2).point l) (site.chart o) z width ≤ 0) →
    (∀ i j : I₀, E₀.registeredFeedbackLive R step width par.β
      ((site.chart (owner i.1.val)).symm (c i)) j → ∀ m : Fin (q+1),
      ‖d^m.val • (Hⱼ j m.val).chartRead i.1 (c i)‖ ≤ K m) →
    (∀ i : I₀, active * (‖read i‖ * a * ∑ m, K m) ≤ η * B i) →
    (∀ j, (seed j).registeredVanish R E₀ {y | ¬ E₀.registeredFeedbackLive R step width par.β y j}) ∧
    (∀ i, ∑ j, |response i j| ≤ η * B i) ∧
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (a * ∑ m : Fin (q+1), d^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale (d^m.val) (finiteNormalMean Finset.univ (P j m)))
        let raw := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let combined := registeredSignedMeanScale a raw
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => a • ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  classical
  intro width d a frozen I₀ loc c B seed Hⱼ density response read active spacing floor zero bound cap
  have pa : 0 < a := pow_pos width.property _
  have off (j : I₀) : (seed j).registeredVanish R E₀
      {y | ¬ E₀.registeredFeedbackLive R step width par.β y j} :=
    E₀.registered_normalized_off R step width par.β j (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2) (zero j)
  have rows (i : I₀) : ∑ j, |response i j| ≤ η * B i := by
    have pre := E₀.registered_signed_live_row R order q par step width w spacing bumps count sheets
      seed off (fun m => K m/a) (fun m => div_nonneg (nn m) pa.le) i (by
        intro j hit m
        change _ ≤ a * (K m/a)
        rw [mul_div_cancel₀ _ pa.ne']
        exact bound i j hit m)
    simp only [response,abs_mul,abs_of_pos pa,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left pre pa.le).trans
    apply le_trans _ (cap i)
    change a * (active * (‖read i‖ * a * ∑ m, K m / a)) ≤ _
    rw [← Finset.sum_div]
    exact le_of_eq (by field_simp [pa.ne'] <;> ring)
  refine ⟨off,rows,?_⟩
  have hp (i : I₀) : 0 < B i := by
    have hit : c i ∈ (E₀.equation R i.1).domain :=
      (E₀.buffer i.1.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (Metric.closedBall (R i.1.val).center (E₀.width i.1.val))
          (isCompact_closedBall _ _) step _).mp (loc i).2.property)
    exact floor i.1 (loc i).1 ⟨c i,hit⟩
  obtain ⟨u,pos,close,solve,balance⟩ := registered_slot_feedback B hp response small rows
  choose P support germs placed using fun j : I₀ => (seed j).registered_signed_triangle R E₀ order q
  refine ⟨u,pos,close,?_,P,support,germs,?_⟩
  · intro i
    simpa only [response,registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add]
      using solve i
  intro normal raw combined fresh o ob changed base strain prior signed poly residual
  have eq : EqOn (changed - base + strain) residual ob.target := by
    intro y hy
    let measured := fun j : I₀ => (atoms j.1 j.2).diagonal (prim j.1 j.2) ob y
    let column := fun j => chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (normal j).field) y
    have target (j : I₀) : a⁻¹ • (prior y j - measured j) - column j =
        ∑ m : Fin (q+1), d^m.val • poly j m.val y := by
      have h : chartTensorField ob (seed j).tensorField.val y - column j =
          ∑ m : Fin (q+1), d^m.val • poly j m.val y := (placed j d o).1 hy
      have read : chartTensorField ob (seed j).tensorField.val y = a⁻¹ • (prior y j - measured j) :=
        congrFun (E₀.registered_normalized_read R width (atoms j.1 j.2) (frozen j.1 j.2)
          (prim j.1 j.2) ob) y
      rw [read] at h
      exact h
    have actual : changed y = ∑ j, u j • measured j :=
      E₀.registered_sheet_read R order step atoms prim u pos ob y
    have original : base y = ∑ i : I₀, prior y i := by
      dsimp only [base]
      rw [E₀.registered_grid_tensor_chart R order step atoms frozen ob, Fintype.sum_sigma]
    have sum : strain y = a • ∑ j, u j • column j := by
      exact (signed_scaled_strain (site:=site) a raw ob y).trans
        (congrArg (fun F : ChartForm X => a • F) (signedNormalRead (site:=site) u normal ob y))
    change changed y - base y + strain y = _
    rw [actual,original,sum]
    exact normalizedFeedback q d a pa.ne' density B u (prior y) measured column
      (fun j m => poly j m y) (balance (ChartForm X) (prior y) measured) target
  exact ⟨eq,fun k => eq.iteratedFDerivWithin (𝕜:=ℝ) k⟩

set_option maxHeartbeats 25000000 in
theorem ReachedGaussianPartition.registered_normalized_normal_price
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
    (within : (d:ℝ) ≤ w) (B K : ℝ) (nonneg : 0 ≤ K)
    (row : ∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) d (R i.val).active (R i.val).normal.row B)
    (frame : ∀ i : ↥E₀.labels,
      WeightedJetBound (J+1) d (R i.val).active (R i.val).normal.frame 2)
    (full : ∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).active,
      FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z))
    (Dₜ Dₙ : Fin (q+1) → ℝ)
    (target : ∀ j (m : Fin (q+1)) (i : ↥E₀.labels),
      WeightedJetBound (J+1) d (E₀.equation R i).domain (fun z => (d:ℝ)^m.val •
        ((seed j).registeredSignedStage R E₀ order m.val).chartRead i z) (Dₜ m))
    (primary : ∀ j (m : Fin (q+1)) (i : ↥E₀.labels),
      WeightedJetBound (J+1) d (E₀.equation R i).domain (fun z => (d:ℝ)^m.val •
        ((seed j).registeredSignedStage R E₀ order m.val).localPrimary R E₀ order 1 0 0 i z) (Dₙ m))
    (u : E₀.registeredSheetIndex R step → ℝ) {η : ℝ} (small : η < 1/2)
    (pos : ∀ i, 0 < u i) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (o : L) (z : X) (hz : z ∈ site.obs o) (t : ℕ) (ht : t ≤ J) :
    let e := site.chart o
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
    let raw := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    let combined := registeredSignedMeanScale ((d:ℝ)^2) raw
    let amp := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead tensor‖*Dₙ m
    let cost := fun m => |originalMeanGeometryFee (h:=h) tensor J B 2 K * force m|
    let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(normalMeanChartPrice site J : ℝ)
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (combined.field ∘ (e.symm : X → M)) z‖ ≤
      (d:ℝ) * active * transport * (∑ m, cost m) / (1-η) := by
  classical
  intro e normal raw combined amp force cost transport active
  have native (j) (m : Fin (q+1)) (i : ↥E₀.labels) :
      ForcingJet J d (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((P j m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
        (cost m / (d:ℝ)^(m.val+1)) := by
    have jet := (((seed j).registeredSignedStage R E₀ order m.val).registered_signed_native
      R E₀ order q J (P j m) (germs j m) i m d w within bumps site.smallScale B K (Dₜ m) (Dₙ m)
      nonneg (row i) (frame i) (full i) (target j m i) (primary j m i)).2
    apply jet.increase
    apply div_le_div_of_nonneg_right _ (pow_nonneg d.property.le _)
    dsimp only [cost,force,originalMeanGeometryFee]
    rw [← mul_assoc]
    exact le_abs_self _
  have estimate := E₀.registered_signed_normal_total R order q J par step d w spacing one bumps
    count sheets seed off P supp germs cost (fun _ => abs_nonneg _) native u small pos close o z hz t ht
  let f := raw.field ∘ (e.symm : X → M)
  have hit : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale hz
  have reg : ContDiffAt ℝ (t+1:ℕ) f z :=
    ((raw.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (signedObserverAtlas (site:=site) o) hit)).contDiffAt).of_le (by simp)
  change (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) (fun y => (d:ℝ)^2 • f y) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos d.property _),
    mul_left_comm]
  change (d:ℝ)^t * ‖iteratedFDeriv ℝ (t+1) f z‖ ≤
    active * (transport / (d:ℝ) * ∑ m, cost m) / (1-η) at estimate
  refine (mul_le_mul_of_nonneg_left estimate (sq_nonneg (d:ℝ))).trans ?_
  have denom : 1-η ≠ 0 := by linarith
  exact le_of_eq (by field_simp [denom,d.property.ne'] <;> ring)


/-- Supply costs per stage of the normalized signed grid error. The
same gain vector works on every observer and for every derivative.
The d² factor is outside the stage and sheet sums. -/
theorem registered_normalized_observer {I : Type*} [Fintype I] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (d : Pos) (q : ℕ)
    (u : I → ℝ) {η : ℝ} (small : η < 1/2) (pos : ∀ i, 0 < u i)
    (close : ∀ i, |u i - 1| ≤ η/(1-η)) (O : Set X) (op : IsOpen O) (z : X) (hz : z ∈ O)
    (k : ℕ) (f : X → V) (err : I → Fin (q+1) → X → V)
    (same : EqOn f (fun y => (d:ℝ)^2 • ∑ j, u j • ∑ m : Fin (q+1), (d:ℝ)^m.val • err j m y) O)
    (reg : ∀ j m, ContDiffAt ℝ k (err j m) z)
    (fee : I → Fin (q+1) → ℝ)
    (paid : ∀ j m, (d:ℝ)^m.val * ‖iteratedFDeriv ℝ k (err j m) z‖ ≤ fee j m) :
    ‖iteratedFDerivWithin ℝ k f O z‖ ≤ (d:ℝ)^2 * (∑ j, ∑ m, fee j m) / (1-η) := by
  let g := fun j => fun y => ∑ m : Fin (q+1), (d:ℝ)^m.val • err j m y
  let F := fun j => fun y => (d:ℝ)^2 • g j y
  have eq : EqOn f (fun y => ∑ j, u j • F j y) O := by
    intro y hy
    rw [same hy,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have smooth (j : I) : ContDiffAt ℝ k (g j) z :=
    ContDiffAt.sum (fun m _ => (reg j m).const_smul ((d:ℝ)^m.val))
  have cost (j : I) : ‖iteratedFDerivWithin ℝ k (F j) O z‖ ≤ (d:ℝ)^2 * ∑ m, fee j m := by
    rw [iteratedFDerivWithin_of_isOpen k op hz]
    dsimp only [F]
    rw [iteratedFDeriv_const_smul_apply' (smooth j),norm_smul,Real.norm_eq_abs,
      abs_of_pos (pow_pos d.property _)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    dsimp only [g]
    rw [iteratedFDeriv_fun_sum_apply (fun m _ => (reg j m).const_smul ((d:ℝ)^m.val))]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro m _
    rw [iteratedFDeriv_const_smul_apply' (reg j m),norm_smul,Real.norm_eq_abs,
      abs_of_pos (pow_pos d.property _)]
    exact paid j m
  have result := corrected_cubature_observer_jet (fun _ => 1) u (η:=η) (by linarith) pos
    (fun i => by simpa only [mul_one] using close i) op hz k f F eq
    (fun j => (smooth j).const_smul ((d:ℝ)^2)) (fun j => (d:ℝ)^2 * ∑ m, fee j m) cost
  simpa only [one_mul,Finset.mul_sum] using result

#print axioms ReachedGaussianPartition.registered_normalized_start
#print axioms ReachedGaussianPartition.registered_normalized_upgrade
#print axioms ReachedGaussianPartition.registered_normalized_normal_price
#print axioms registered_normalized_observer


variable (H₁ : ReachedGaussianTarget R E₀)

theorem ReachedGaussianTarget.registered_signed_previous (order j : ℕ) (i : ↥E₀.labels)
    {z : X} (hz : z ∈ (E₀.equation R i).domain) :
    let stages := H₁.registeredSignedStage R E₀ order
    (stages (j+1)).chartRead i z =
      -∑ b : Fin (j+1), ∑ l : ↥E₀.labels,
        integerFeedbackStressRead (E₀.equation R i).stress
          (chartTensorField (site.chart (owner i.val))
            ((stages ((j+1)-(b.val+1))).contribution R E₀ order 1 (b.val+1) 0 l).val z) := by
  intro stages
  rw [(stages (j+1)).same i hz,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead]
  dsimp only [stages]
  rw [H₁.registered_signed_succ R E₀ order j]
  simp only [Function.comp_apply,gaugeTensorSumChart,ReachedGaussianTarget.totalCoefficient,
    one_smul,neg_one_smul,map_neg,map_sum]

set_option maxHeartbeats 14000000 in
theorem ReachedGaussianTarget.registered_signed_observed_step (order j:ℕ)
    (i:↥E₀.labels) (w v:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (J:ℕ)
    (fee:Fin (j+1)→ℝ) (nn:∀b,0≤fee b) :
    let O:=(E₀.equation R i).domain
    let ob:=site.chart (owner i.val)
    let read:=integerFeedbackStressRead (E₀.equation R i).stress
    let stages:=H₁.registeredSignedStage R E₀ order
    let before:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
    let gain:=(v:ℝ)^(j+1)
    (∀b:Fin (j+1),∀l:↥E₀.labels,∀z∈O,ob.symm z∈tsupport (E₀.amplitude R l) →
      ∀p≤J,(v:ℝ)^p*‖iteratedFDeriv ℝ p (fun y=>gain • chartTensorField ob
        ((stages (before b)).contribution R E₀ order 1 (b.val+1) 0 l).val y) z‖≤fee b) →
    WeightedJetBound J v O (fun z=>gain • (stages (j+1)).chartRead i z)
      (‖read‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,fee b)) := by
  classical
  intro O ob read stages before gain per
  let K:=physicalMaterialOverlap (n:=n) M L
  let row:=fun (b:Fin (j+1)) (z:X)=>∑l:↥E₀.labels,gain • chartTensorField ob
    ((stages (before b)).contribution R E₀ order 1 (b.val+1) 0 l).val z
  have openO:IsOpen O:=(E₀.equation R i).openDomain
  have into:O⊆ob.target:=(E₀.equation R i).inside
  have smooth (b:Fin (j+1)):ContDiffOn ℝ ∞ (row b) O:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro l _
    exact (((stages (before b)).contribution_regular R E₀ order 1 (b.val+1) 0 l ob
      (signedObserverAtlas (site:=site) _)).mono into).const_smul gain
  have each (b):JetBudget J v O O (row b) ((K:ℝ)*fee b):=
    ⟨(smooth b).of_le (by simp),(stages (before b)).sum_observed_contributions R E₀ order 1
      (b.val+1) 0 (owner i.val) w v bumps gain J O into (fee b) (nn b) (per b)⟩
  have total:=sum_material_jets openO row (fun b=>(K:ℝ)*fee b) each
  let all:=fun z=>∑b,row b z
  have cost:WeightedJetBound J v O all ((K:ℝ)*∑b,fee b):=by
    simpa only [all,Finset.sum_apply,Finset.mul_sum] using total.2
  have reg:ContDiffOn ℝ ∞ all O:=ContDiffOn.sum (s:=Finset.univ) (fun b _=>smooth b)
  let negRead:ChartForm X→L[ℝ]StrongDual ℝ S:=-read
  have lc:‖negRead‖≤‖read‖:=by simp only [negRead,norm_neg,le_refl]
  have charged:=weighted_jet_linear_image negRead all openO reg Subset.rfl v J lc cost
  refine ⟨charged.1,?_⟩
  intro p hp z hz
  have «near»:(fun y=>gain • (stages (j+1)).chartRead i y)=ᶠ[𝓝 z] negRead ∘ all:=by
    filter_upwards [openO.mem_nhds hz] with y hy
    rw [H₁.registered_signed_previous R E₀ order j i hy]
    simp only [Function.comp_apply,read,negRead,all,
      row,before,stages,map_sum,map_smul,ContinuousLinearMap.neg_apply,Finset.smul_sum,smul_neg]
  rw [(«near».iteratedFDeriv ℝ p).eq_of_nhds]
  exact charged.2 p hp z hz

set_option maxHeartbeats 18000000 in
theorem ReachedGaussianTarget.registered_signed_native_step (order j J:ℕ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint:ℝ) (positive:0<rate) (mpos:1≤mass)
    (counts:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (density:Fin (j+1)→ℝ) (nn:∀b,0≤density b) :
    let o:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=H₁.registeredSignedStage R E₀ order
    let prev:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let bill:=fun b:Fin (j+1)=>materialTensorPullbackPrice J A*((1+mass*density b)*
      nativeMaterialCoefficientPrice n count J (b.val+1) ampFee mass joint rate value positive)
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(b:Fin (j+1)) (i:↥E₀.labels) a,WeightedJetBound (J+(b.val+1)) v (o i)
      (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order 1 0 i a z) (density b)) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice (J+(j+1)) v K joint) →
    ∀i:↥E₀.labels,WeightedJetBound J v (o i)
      (fun z=>(v:ℝ)^(j+1) • (stages (j+1)).chartRead i z)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*∑b,bill b)) := by
  classical
  intro o stages prev A ampFee bill lawMass sheetMass weights gauss observer
  have trans:1≤A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
    site.window (fun l=>(site.closed l).isCompact) site.inside (J+1)).choose_spec.1
  have T:0≤materialTensorPullbackPrice J A:=by
    have np:0≤A:=zero_le_one.trans trans
    dsimp only [materialTensorPullbackPrice]
    positivity
  have cost (b:Fin (j+1)):0≤bill b:=mul_nonneg T
    (mul_nonneg (by have m:0≤mass:=zero_le_one.trans mpos; have d:=nn b; positivity)
      (nativeMaterialCoefficientPrice_nonneg _ _ _ _ _ _ _ _ _ mpos positive))
  have stress:(E₀.equation R observer).stress=tensor:=(R observer.val).tensor_eq
  have read:‖integerFeedbackStressRead tensor‖=‖integerFeedbackStressRead (E₀.equation R observer).stress‖:=
    congrArg (fun t:S≃ₗ[ℝ]SymmetricSquare X=>‖integerFeedbackStressRead t‖) stress.symm
  rw [read]
  apply H₁.registered_signed_observed_step R E₀ order j observer w v bumps J bill cost
  intro b i z hz live p hp
  let Hᵢ:=stages (prev b)
  let k:=b.val+1
  have deg:k≤j+1:=b.isLt
  have sum:prev b+k=j+1:=Nat.sub_add_cancel deg
  have fees (a:Fin (R i.val).packet.count):WeightedJetBound (J+k) v (o i)
      (Hᵢ.densityRead R E₀ order 1 0 i a) (density b/(v:ℝ)^(prev b)):=
    unscale_material_source (E₀.equation R i).openDomain _ (Hᵢ.densityRead_spec R E₀ order 1 0 i a).1.contDiffOn
      v _ _ (weights b i a)
  have gaussian:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (J+k) v K joint:=by
    intro K fits a size co same l
    have r:=gauss i K fits a size co same l
    exact ⟨r.1,fun m hm=>r.2 m (hm.trans (Nat.add_le_add_left deg J))⟩
  have native:=Hᵢ.normalized_native_tensor_at_degree R E₀ order 1 (prev b) k 0 i count (counts i) (cut i)
    rate value positive (damping i) J w v within one bumps siteSmall mass (density b) joint mpos (nn b)
    (lawMass i) (sheetMass i) fees gaussian
  rw [sum] at native
  have obs:z∈CenteredGaussianMenu.sourceInterior site (owner observer.val):=
    (R observer.val).source (subset_closure hz)
  have result:=Hᵢ.active_pullback_price R E₀ order 1 k 0 i (owner observer.val) w v bumps
    siteSmall one ((v:ℝ)^(j+1)) J _ native z obs live
  exact result.2 p hp z (mem_singleton z)

set_option maxHeartbeats 24000000 in
theorem ReachedGaussianTarget.registered_signed_source_jets (order depth:ℕ) (initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=H₁.registeredSignedStage R E₀ order
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth v K joint) →
    (∀i,WeightedJetBound depth v (O i) ((stages 0).chartRead i) initial) →
    ∀k≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-k) v (O i) (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k) ∧
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order 1 0 i a z)
        (sheet (depth-k)*max ‖(0:ℝ)‖ (price k)) := by
  classical
  intro O stages A ampFee sheet tensorFee reader price angular masses full «hull» ordinary gaussian initialJet
  have size (i:↥E₀.labels):(R i.val).packet.count≤count:=by
    have eq:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have sNon (k:ℕ):0≤sheet k:=by
    have fee:0≤materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k:=
      Finset.sum_nonneg (fun b _=>(exists_material_sheet_jet_fee _ _ b _ _ hγ k).choose_spec.1.le)
    have sl:0≤slow:=zero_le_one.trans oneSlow
    dsimp only [sheet]
    positivity
  have getSheet (k:ℕ) (i:↥E₀.labels)
      (source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k)) :
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order 1 0 i a z)
        (sheet (depth-k)*max ‖(0:ℝ)‖ (price k)):=by
    have raw:WeightedJetBound (depth-k) v (O i) ((R i.val).packet.templateRaw (slots i)) slow:=
      ⟨(ordinary i).1,fun l hl=>(ordinary i).2 l (hl.trans (Nat.sub_le _ _))⟩
    have same (a) : (stages k).densityRead R E₀ order 1 0 i a =
        (stages k).densityRead R E₀ order k 0 i a := by
      funext y
      simp [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected]
    simp_rw [same]
    exact (stages k).normalized_sheet_price R E₀ order k 0 i (slots i) count (number i) M₀ γ hγ
      (depth-k) v one slow (price k) oneSlow (full i) («hull» i) raw source
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro admissible i
    have source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k):=by
      cases k with
      | zero =>
        simpa only [Nat.sub_zero,pow_zero,one_smul,price,materialFeedbackPrice_zero] using initialJet i
      | succ j =>
        let J:=depth-(j+1)
        let prev:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
        let dens:=fun b:Fin (j+1)=>sheet (depth-prev b)*max ‖(0:ℝ)‖ (price (prev b))
        have dn (b:Fin (j+1)):0≤dens b:=
          mul_nonneg (sNon _) ((norm_nonneg _).trans (le_max_left _ _))
        have total:J+(j+1)=depth:=Nat.sub_add_cancel admissible
        have earlier (b:Fin (j+1)):prev b<j+1:=by dsimp only [prev]; have h:=b.isLt; omega
        have exactOrder (b:Fin (j+1)):J+(b.val+1)=depth-prev b:=by
          dsimp only [J,prev]
          have h:=b.isLt
          omega
        have lower (b:Fin (j+1)) (l:↥E₀.labels) (a:Fin (R l.val).packet.count):
            WeightedJetBound (J+(b.val+1)) v (O l)
              (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order 1 0 l a z) (dens b):=by
          rw [exactOrder]
          exact (ih (prev b) (earlier b) ((earlier b).le.trans admissible) l).2 a
        have g:∀(l:↥E₀.labels) K,K⊆(R l.val).packet.window →
            (R l.val).packet.JointCoefficientPrice (J+(j+1)) v K joint:=by
          simpa only [total] using gaussian
        have actual:=H₁.registered_signed_native_step R E₀ order j J w v within one bumps small count
          rate value mass joint positive mpos size cut damping dens dn angular masses lower g i
        have priceEq:price (j+1)=reader*∑b:Fin (j+1),tensorFee J (b.val+1)*(1+mass*dens b):=
          materialFeedbackPrice_succ initial mass reader sheet tensorFee 0 depth j
        rw [priceEq]
        let norm0:=‖integerFeedbackStressRead tensor‖
        let pack:ℝ:=physicalMaterialOverlap (n:=n) M L
        let tcost:=materialTensorPullbackPrice J (A J)
        let base:=fun b:Fin (j+1)=>nativeMaterialCoefficientPrice n count J (b.val+1) (ampFee J)
          mass joint rate value positive
        change WeightedJetBound J v (O i) _ (norm0*(pack*∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))) at actual
        change WeightedJetBound J v (O i) _ ((norm0*pack)*∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b))
        have eqn:(∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))=∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b):=
          Finset.sum_congr rfl (fun b _=>by ring)
        simpa only [eqn,mul_assoc] using actual
    exact ⟨source,getSheet k i source⟩

set_option maxHeartbeats 8000000 in
/-- The same signed history pays the local leading tensor. In particular
the label is still one at m=0, and no extra derivative of the density is used. -/
theorem ReachedGaussianTarget.registered_signed_primary
    (order m J : ℕ) (i : ↥E₀.labels)
    (count : ℕ) (counted : (R i.val).packet.count ≤ count)
    (cut : (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (positive : 0 < rate)
    (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (w d : Pos) (within : (d:ℝ) ≤ w) (one : (d:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (mass density joint : ℝ) (mpos : 1 ≤ mass) (dn : 0 ≤ density) :
    let O := (E₀.equation R i).domain
    let G := E₀.gaussian R order i
    let T := H₁.registeredSignedStage R E₀ order m
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    G.law₀.real univ ≤ mass → (∀ a, ((R i.val).packet.density a:ℝ) ≤ mass) →
    (∀ a, WeightedJetBound J d O (fun z => (d:ℝ)^m • T.densityRead R E₀ order 1 0 i a z) density) →
    (∀ U ⊆ (R i.val).packet.window, (R i.val).packet.JointCoefficientPrice J d U joint) →
    WeightedJetBound J d O (fun z => (d:ℝ)^m • T.localPrimary R E₀ order 1 0 0 i z)
      ((1+mass*density)*nativeMaterialCoefficientPrice n count J 0 A mass joint rate value positive) := by
  intro O G T A law sheets rows prices
  exact T.normalized_native_tensor_at_degree R E₀ order 1 m 0 0 i count counted cut rate value
    positive early J w d within one bumps site.smallScale mass density joint mpos dn law sheets
    (fun a => unscale_material_source (E₀.equation R i).openDomain _
      (T.densityRead_spec R E₀ order 1 0 i a).1.contDiffOn d m density (rows a)) prices

#print axioms ReachedGaussianTarget.registered_signed_source_jets
#print axioms ReachedGaussianTarget.registered_signed_primary

end NormalizedColumns

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
