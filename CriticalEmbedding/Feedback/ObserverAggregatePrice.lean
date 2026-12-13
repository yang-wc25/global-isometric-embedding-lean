import CriticalEmbedding.Feedback.ObserverSheetPrices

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
section ObserverNodePrices
open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

section AggregateSignedHistory

open Metric GlobalEmbedding.Paper.SymmetricSquareNorms Installation.NativeAccelerationJets

private theorem history_deriv_sum {I : Type*} [Fintype I] (coeff : I → ℝ) (k : ℕ)
    (f : I → ℝ → ℝ) (g : ℝ → ℝ) (sm : ∀ i, ContDiff ℝ ∞ (f i))
    (eq : g =ᶠ[𝓝 0] (fun d => ∑ i, coeff i * f i d)) :
    iteratedDeriv k g 0 = ∑ i, coeff i * iteratedDeriv k (f i) 0 := by
  have reg (i) : ContDiffAt ℝ k (f i) 0 := (sm i).contDiffAt.of_le (by simp)
  have h : g =ᶠ[𝓝 0] (∑ i, coeff i • f i) := by
    filter_upwards [eq] with x hx
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hx
  rw [iteratedDeriv_eq_iteratedFDeriv,(h.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_sum_apply (fun i _ => (reg i).const_smul (coeff i))]
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
  change ev (∑ i, iteratedFDeriv ℝ k (coeff i • f i) 0) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_const_smul_apply' (reg i),map_smul,iteratedDeriv_eq_iteratedFDeriv]
  rfl

set_option maxHeartbeats 10000000 in
/-- Pull out the exact signed density at the displaced center, retaining
the original angular law, packet and both mass correction slots. -/
theorem ReachedGaussianTarget.registered_moving_factor (H₁ : ReachedGaussianTarget R E₀)
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (test : Fin n)
    (slot : (X × X) ⊕ Option X) (z y : X) (d : ℝ) :
    let G := E₀.gaussian R order i
    movingAngularSlot G a (H₁.coefficient R E₀ order 1 0 i a) slot z y d =
      H₁.densityRead R E₀ order 1 0 i a (z-d • y) *
        movingAngularSlot G a (E₀.unitPacket R order i a) slot z y d := by
  intro G
  let c := E₀.unitPacket R order i a
  let U := GaussianSourcePlan.angularMenu (G.menu a) c.raw c.smooth c.density c.smoothDensity
    ((R i.val).packet.commonBody ×ˢ ({(0:ℝ)} ×ˢ c.compactCenters))
    (G.compactAngle.prod (isCompact_singleton.prod c.compact))
    c.floor.choose c.floor.choose_spec.1 c.floor.choose_spec.2
  let T := H₁.registeredSignedMenu R E₀ order i a
  let ρ := H₁.densityRead R E₀ order 1 0 i a (z-d • y)
  change (∫ θ : (R i.val).packet.commonBody,
    translatedPacketSlot T slot ((θ.val,(d,z-d • y)),y) ∂G.law₀) =
    ρ * ∫ θ : (R i.val).packet.commonBody,
      translatedPacketSlot U slot ((θ.val,(d,z-d • y)),y) ∂G.law₀
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with θ
  let p := (θ.val,(d,z-d • y))
  have weight : (T.mark p).weight = ρ * (U.mark p).weight := by
    change ((H₁.coefficient R E₀ order 1 0 i a).density p * (c.raw p).weight) =
      ρ * (c.density p * (c.raw p).weight)
    exact mul_assoc _ _ _
  change translatedPacketSlot T slot (p,y) = ρ * translatedPacketSlot U slot (p,y)
  cases slot with
  | inl pair =>
    simp only [translatedPacketSlot,GrowingPrimaryMenu.fullSlot,PolynomialMark.cutSlot,weight,mul_assoc]
    <;> rfl
  | inr dir =>
    cases dir with
    | none =>
      simp only [translatedPacketSlot,positionMassRead,positionMassDensity,weight,mul_assoc]
      <;> rfl
    | some v =>
      change positionMassRead T (some v) (p,y) = ρ * positionMassRead U (some v) (p,y)
      rw [positionMassRead_some T (G.menu a).plateau test,positionMassRead_some U (G.menu a).plateau test]
      simp only [weight,mul_assoc]
      <;> rfl

private theorem ReachedGaussianTarget.history_moving_smooth (H₁ : ReachedGaussianTarget R E₀)
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (test : Fin n)
    (slot : (X × X) ⊕ Option X) (z y : X) :
    ContDiff ℝ ∞ (movingAngularSlot (E₀.gaussian R order i) a
      (H₁.coefficient R E₀ order 1 0 i a) slot z y) := by
  let G := E₀.gaussian R order i
  letI := G.law₀_finite
  letI : CompactSpace (R i.val).packet.commonBody := isCompact_iff_compactSpace.mp G.compactAngle
  let menu := H₁.registeredSignedMenu R E₀ order i a
  have regular : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  exact (angularIntegral_smooth G.law₀ (fun θ : (R i.val).packet.commonBody => θ.val) continuous_subtype_val
    _ regular).comp (show ContDiff ℝ ∞ (fun d : ℝ => ((d,z-d • y),y)) by fun_prop)

variable {I : Type*} [Fintype I] (targets : I → ReachedGaussianTarget R E₀)
  (coeff : I → ℝ) (H₁ : ReachedGaussianTarget R E₀)

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_moving_sum (order : ℕ) (i : ↥E₀.labels)
    (a : Fin (R i.val).packet.count) (test : Fin n) (slot : (X × X) ⊕ Option X) (k : ℕ)
    (agree : ∀ z ∈ (E₀.equation R i).domain, H₁.chartRead i z = ∑ j, coeff j • (targets j).chartRead i z)
    {z : X} (hz : z ∈ (E₀.equation R i).domain) :
    let G := E₀.gaussian R order i
    originalMovingSlotCoefficient G a (H₁.coefficient R E₀ order 1 0 i a) slot k z =
      ∑ j, coeff j * originalMovingSlotCoefficient G a ((targets j).coefficient R E₀ order 1 0 i a) slot k z := by
  intro G
  let F := fun T : ReachedGaussianTarget R E₀ =>
    movingAngularSlot G a (T.coefficient R E₀ order 1 0 i a) slot z
  have eq (y : X) : F H₁ y =ᶠ[𝓝 0] (fun d => ∑ j, coeff j * F (targets j) y d) := by
    have atZero : Tendsto (fun d : ℝ => z-d • y) (𝓝 0) (𝓝 z) := by
      simpa using ((show Continuous (fun d : ℝ => z-d • y) by fun_prop).tendsto 0)
    filter_upwards [atZero.eventually ((E₀.equation R i).openDomain.mem_nhds hz)] with d hd
    have den : H₁.densityRead R E₀ order 1 0 i a (z-d • y) =
        ∑ j, coeff j * (targets j).densityRead R E₀ order 1 0 i a (z-d • y) := by
      simp [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
        agree _ hd,map_sum,map_smul,smul_eq_mul]
    have factor (T : ReachedGaussianTarget R E₀) : F T y d =
        T.densityRead R E₀ order 1 0 i a (z-d • y) * movingAngularSlot G a (E₀.unitPacket R order i a) slot z y d :=
      T.registered_moving_factor R E₀ order i a test slot z y d
    simp only [factor,den,Finset.sum_mul,mul_assoc]
  have der (y : X) := history_deriv_sum coeff k (fun j => F (targets j) y) (F H₁ y)
    (fun j => (targets j).history_moving_smooth R E₀ order i a test slot z y) (eq y)
  obtain ⟨r₀,hr,inside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((E₀.equation R i).openDomain.mem_nhds hz)
  have int (j : I) : Integrable (fun y => iteratedDeriv k (F (targets j) y) 0) := by
    obtain ⟨η,hη,_,_,get⟩ := original_integrated_spatial_remainder G a
      ((targets j).coefficient R E₀ order 1 0 i a) z hr inside
    obtain ⟨_,_,jet⟩ := get test slot k
    exact (jet η ⟨hη,le_rfl⟩ z (mem_closedBall_self (half_pos hr).le)).2.1 k le_rfl
  change (k.factorial:ℝ)⁻¹ * (∫ y, iteratedDeriv k (F H₁ y) 0) =
    ∑ j, coeff j * ((k.factorial:ℝ)⁻¹ * ∫ y, iteratedDeriv k (F (targets j) y) 0)
  simp_rw [der]
  rw [integral_finsetSum _ (fun j _ => (int j).const_mul (coeff j)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,mul_left_comm]

set_option maxHeartbeats 15000000 in
/-- On the support the chart transition transports both slots through
the same tangent map. Outside the support every contribution is zero. -/
theorem ReachedGaussianPartition.registered_contribution_sum (order k : ℕ) (i : ↥E₀.labels)
    (agree : ∀ z ∈ (E₀.equation R i).domain, H₁.chartRead i z = ∑ j, coeff j • (targets j).chartRead i z)
    (o : L) (z : X) (hz : z ∈ (site.chart o).target) :
    let field := fun T : ReachedGaussianTarget R E₀ =>
      chartTensorField (site.chart o) (T.contribution R E₀ order 1 k 0 i).val z
    field H₁ = ∑ j, coeff j • field (targets j) := by
  intro field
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
    let localForm := fun T : ReachedGaussianTarget R E₀ => T.localPrimary R E₀ order 1 k 0 i (back z)
    have native : localForm H₁ = ∑ j, coeff j • localForm (targets j) := by
      apply signedChartSlots
      intro a b
      let G := E₀.gaussian R order i
      let α := materialChartPart e (E₀.amplitude R i)
      let u := nativeSlotBasis n a
      let v := nativeSlotBasis n b
      let term := fun (T : ReachedGaussianTarget R E₀) (l : Fin (R i.val).packet.count) =>
        originalMaskedCoefficient G l (T.coefficient R E₀ order 1 0 i l) α u v k (back z)
      have key (T : ReachedGaussianTarget R E₀) : localForm T u v = ∑ l, term T l := by
        dsimp only [localForm]
        rw [← T.own_tensor_chart R E₀ order 1 k 0 i (e.map_source loc.1)]
        exact ((material_table_masked_coefficient G (E₀.energy R order i)
          (T.coefficient R E₀ order 1 0 i) α a b (T.thick R E₀ order 1 0 i) k ⟨back z,room⟩).trans
          (T.contribution_slot R E₀ order 1 k 0 i ⟨back z,room⟩ a b).symm).symm
      change localForm H₁ u v = (∑ j, coeff j • localForm (targets j)) u v
      simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,key,Finset.mul_sum]
      rw [Finset.sum_comm (s:=(Finset.univ : Finset I)) (t:=Finset.univ)]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [term,originalMaskedCoefficient]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s:=(Finset.univ : Finset I)) (t:=Finset.univ)]
      apply Finset.sum_congr rfl
      intro m _
      by_cases h : maskedMomentDegree m ≤ k
      · simp only [if_pos h]
        rw [E₀.registered_moving_sum R targets coeff H₁ order i l a _ _ agree room,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · simp only [if_neg h,mul_zero,Finset.sum_const_zero]
    have pull (T : ReachedGaussianTarget R E₀) :
        field T = (localForm T).bilinearComp (fderiv ℝ back z) (fderiv ℝ back z) :=
      materialPatchTensor_observed e (site.chart o) (signedObserverAtlas (site:=site) _)
        (signedObserverAtlas (site:=site) _) (T.localPrimary R E₀ order 1 k 0 i)
        (T.localPrimary_symmetric R E₀ order 1 k 0 i) hz loc.1
    simp only [pull,native]
    ext u v
    change (∑ j, coeff j • localForm (targets j)) (fderiv ℝ back z u) (fderiv ℝ back z v) = _
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    <;> rfl
  · have off (T : ReachedGaussianTarget R E₀) : field T = 0 :=
      (T.observer_off_amplitude R E₀ order 1 k 0 i o z hz live).eq_of_nhds
    simp only [off,smul_zero,Finset.sum_const_zero]

set_option maxHeartbeats 12000000 in
/-- Pass a linear identity through every signed history stage. Equality
is asserted on the actual open rooms, so no arbitrary extension is compared. -/
theorem ReachedGaussianPartition.registered_history_linear (order : ℕ)
    (sumSeed : ReachedGaussianTarget R E₀)
    (initial : ∀ (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      sumSeed.chartRead i z = ∑ j, coeff j • (targets j).chartRead i z) :
    let row := fun k j => (targets j).registeredSignedStage R E₀ order k
    ∀ (k : ℕ) (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (sumSeed.registeredSignedStage R E₀ order k).chartRead i z =
        ∑ j, coeff j • (row k j).chartRead i z := by
  intro row k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i z hz
    cases k with
    | zero =>
      simp only [row,ReachedGaussianTarget.registered_signed_zero]
      exact initial i z hz
    | succ k =>
      let prev := fun b : Fin (k+1) => k+1-(b.val+1)
      let obs := site.chart (owner i.val)
      let read := integerFeedbackStressRead (E₀.equation R i).stress
      let cell := fun (T : ReachedGaussianTarget R E₀) (b : Fin (k+1)) (l : ↥E₀.labels) =>
        read (chartTensorField obs ((T.registeredSignedStage R E₀ order (prev b)).contribution
          R E₀ order 1 (b.val+1) 0 l).val z)
      have unfoldRow (T : ReachedGaussianTarget R E₀) :
          (T.registeredSignedStage R E₀ order (k+1)).chartRead i z = -∑ b, ∑ l, cell T b l :=
        T.registered_signed_previous R E₀ order k i hz
      have cells (b : Fin (k+1)) (l : ↥E₀.labels) :
          cell sumSeed b l = ∑ j, coeff j • cell (targets j) b l := by
        have earlier : prev b < k+1 := by dsimp only [prev]; omega
        have eq := E₀.registered_contribution_sum R (row (prev b)) coeff
          (sumSeed.registeredSignedStage R E₀ order (prev b)) order (b.val+1) l
          (ih (prev b) earlier l) (owner i.val) z ((E₀.equation R i).inside hz)
        simpa only [map_sum,map_smul] using congrArg read eq
      dsimp only [row]
      simp only [unfoldRow,cells,smul_neg,Finset.sum_neg_distrib,Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm (s:=(Finset.univ : Finset I))]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

set_option maxHeartbeats 12000000 in
/-- Aggregate first, then run the registered signed history once. Equality
is asserted on the actual open rooms, so no arbitrary extension is compared. -/
theorem ReachedGaussianPartition.registered_history_sum (order : ℕ) :
    let sumSeed := E₀.registeredAggregateTarget R targets coeff
    let row := fun k j => (targets j).registeredSignedStage R E₀ order k
    ∀ (k : ℕ) (i : ↥E₀.labels) z, z ∈ (E₀.equation R i).domain →
      (sumSeed.registeredSignedStage R E₀ order k).chartRead i z =
        ∑ j, coeff j • (row k j).chartRead i z := by
  intro sumSeed row
  exact E₀.registered_history_linear R targets coeff order sumSeed (fun _ _ _ => rfl)

#print axioms ReachedGaussianPartition.registered_history_linear
#print axioms ReachedGaussianPartition.registered_history_sum

set_option maxHeartbeats 12000000 in
/-- Charge the two covariant slots after summing all centers of one room.
The transition derivatives are sampled only where the amplitude is live. -/
theorem ReachedGaussianTarget.registered_history_transport (i observer : ↥E₀.labels)
    (off : H₁.registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ)
    (J : ℕ) (v : Pos) (one : (v:ℝ) ≤ 1) (fee : ℝ) :
    let e := site.chart (owner i.val)
    let ob := site.chart (owner observer.val)
    let O := (E₀.equation R observer).domain
    WeightedJetBound J v (E₀.equation R i).domain (chartTensorField e H₁.tensorField.val) fee →
    ForcingJet J v O O (chartTensorField ob H₁.tensorField.val)
      (materialTensorPullbackPrice J (registeredNodeTransition site J) * fee) := by
  intro e ob O paid
  let o := owner observer.val
  let g := (e : M → X) ∘ (ob.symm : X → M)
  let Ω := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let V := chartTensorField e H₁.tensorField.val
  let W := chartTensorField ob H₁.tensorField.val
  let tr := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l => (site.closed l).isCompact) site.inside (J+1)
  have he := signedObserverAtlas (site:=site) (owner i.val)
  have ho := signedObserverAtlas (site:=site) o
  have domain : O ⊆ ob.target := (E₀.equation R observer).inside
  have sw : ContDiffOn ℝ ∞ W O := H₁.chart_regular R E₀ observer
  have sv : ContDiffOn ℝ ∞ V (E₀.equation R i).domain := H₁.chart_regular R E₀ i
  have cap : 0 ≤ materialTensorPullbackPrice J (registeredNodeTransition site J) * fee := by
    have nn : 0 ≤ registeredNodeTransition site J := zero_le_one.trans tr.choose_spec.1
    apply mul_nonneg _ paid.1
    dsimp only [materialTensorPullbackPrice]
    positivity
  refine ⟨sw,sw.of_le (by simp),cap,?_⟩
  intro k hk z hz
  by_cases live : ob.symm z ∈ tsupport (E₀.amplitude R i)
  · have hp : ob.symm z ∈ tsupport (E₀.part i : M → ℝ) := by
      rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
    have loc := E₀.subordinate i hp
    have room : g z ∈ (E₀.equation R i).domain := ((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
        (ball_subset_closedBall loc.2))).1
    have source : e.symm (g z) ∈ site.window (owner i.val) :=
      (interior_subset ((R i.val).source (subset_closure room))).2
    have here : z ∈ Ω := ⟨domain hz,loc.1⟩
    have opened : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
    have sg : ContDiffOn ℝ ∞ g Ω := maximalTransition_contDiffOn he ho
    have bounds (l : ℕ) (lo : 1 ≤ l) (hi : l ≤ J+1) :
        ‖iteratedFDeriv ℝ l g z‖ ≤ (registeredNodeTransition site J)^l :=
      tr.choose_spec.2 (owner i.val) o (site.center (owner i.val)) (site.center o) site.scale site.smallScale
        l lo hi z here.1 ⟨(e.left_inv loc.1 : e.symm (g z) = ob.symm z) ▸ source,
          (interior_subset ((R observer.val).source (subset_closure hz))).2⟩
    have atSource : WeightedJetBound J v {g z} V fee := by
      refine ⟨paid.1,?_⟩
      intro l hl y hy
      rw [mem_singleton_iff.mp hy]
      exact paid.2 l hl (g z) room
    have pulled := material_tensor_pullback_point_price g V opened (E₀.equation R i).openDomain
      sg sv z here room v one J tr.choose_spec.1 atSource bounds
    have «near» : W =ᶠ[𝓝 z] (fun y => (V (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)) := by
      filter_upwards [opened.mem_nhds here] with y hy
      dsimp only [W,V]
      rw [chartTensorField_eq_maximalCoordinates,chartTensorField_eq_maximalCoordinates]
      exact maximalTensorCoordinates_transition he ho _ hy.1 hy.2
    rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds]
    exact pulled.2 k hk z (mem_singleton _)
  · have dead : W =ᶠ[𝓝 z] (fun _ => (0 : ChartForm X)) := by
      have outside : ∀ᶠ y in 𝓝 z, ob.symm y ∉ tsupport (E₀.amplitude R i) :=
        (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds (domain hz))).preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
      filter_upwards [outside,ob.open_target.mem_nhds (domain hz)] with y hy hv
      exact off o y hv hy
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact cap

/-- Only an explicitly separated residual changes width. -/
theorem ReachedGaussianPartition.registered_history_split (i : ↥E₀.labels)
    (J : ℕ) (v d : Pos) (main remainder : X → ChartForm X) (fee error : ℝ) :
    let O := (E₀.equation R i).domain
    let e := site.chart (owner i.val)
    ForcingJet J v O O main fee → ForcingJet J d O O remainder error →
    (∀ x ∈ O, (∑ j, coeff j • chartTensorField e (targets j).tensorField.val x) = main x + remainder x) →
    ForcingJet J v O O (chartTensorField e (E₀.registeredAggregateTarget R targets coeff).tensorField.val)
      (fee + (max 1 ((v:ℝ)/(d:ℝ)))^J * error) := by
  intro O e base fine eq
  have op := (E₀.equation R i).openDomain
  refine ForcingJet.congr op Subset.rfl (ForcingJet.add op Subset.rfl base
    (fine.change_width (v:=v) le_rfl Subset.rfl Subset.rfl)) ?_
  intro x hx
  simpa only [ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,Fin.sum_univ_one,
    one_smul,Pi.add_apply] using eq x hx

set_option maxHeartbeats 13000000 in
theorem ReachedGaussianPartition.registered_history_initial
    (rooms : ↥E₀.labels → ReachedGaussianTarget R E₀)
    (off : ∀ i, (rooms i).registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ)
    (w v : Pos) (bumps : E₀.PhysicalBumps R w) (one : (v:ℝ) ≤ 1) (J : ℕ)
    (fee : ℝ) (nn : 0 ≤ fee)
    (paid : ∀ i, WeightedJetBound J v (E₀.equation R i).domain
      (chartTensorField (site.chart (owner i.val)) (rooms i).tensorField.val) fee)
    (observer : ↥E₀.labels) :
    let O := (E₀.equation R observer).domain
    WeightedJetBound J v O (fun x => ∑ i, (rooms i).chartRead observer x)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
        (materialTensorPullbackPrice J (registeredNodeTransition site J)*fee))) := by
  classical
  intro O
  let ob := site.chart (owner observer.val)
  let field := fun i => chartTensorField ob (rooms i).tensorField.val
  let cost := materialTensorPullbackPrice J (registeredNodeTransition site J)*fee
  have each (i) : ForcingJet J v O O (field i) cost :=
    (rooms i).registered_history_transport R E₀ i observer (off i) J v one fee (paid i)
  have openO := (E₀.equation R observer).openDomain
  have smooth : ContDiffOn ℝ ∞ (fun x => ∑ i, field i x) O :=
    ContDiffOn.sum (s:=Finset.univ) fun i _ => (each i).smooth
  have total : WeightedJetBound J v O (fun x => ∑ i, field i x)
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*cost) := by
    have vanishes (i:↥E₀.labels) (x:X) (hx:x∈O) (gone:ob.symm x∉tsupport (E₀.amplitude R i)) :
        field i=ᶠ[𝓝 x] 0:=by
      have h : x ∈ ob.target := (E₀.equation R observer).inside hx
      have outside : ∀ᶠ y in 𝓝 x, ob.symm y ∉ tsupport (E₀.amplitude R i) :=
        (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds h)).preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds gone)
      filter_upwards [outside,ob.open_target.mem_nhds h] with y hy hv
      exact off i _ y hv hy
    obtain ⟨hw,small,inner,covered,overlap,support,form⟩:=bumps
    apply weighted_jet_sum_overlap field openO (fun i => (each i).smooth) Subset.rfl v J
      (physicalMaterialOverlap (n:=n) M L) (fun i => (each i).budget.2) (each observer).budget.2.1
    intro x hx
    let patches:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
      (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
    have subset:Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (field i))⊆
        Finset.univ.filter (fun i:↥E₀.labels=>ob.symm x∈tsupport (patches i)):=by
      intro i hi
      have trueSupport:ob.symm x∈tsupport (E₀.amplitude R i):=by
        by_contra off
        exact (notMem_tsupport_iff_eventuallyEq.mpr (vanishes i x hx off)) (Finset.mem_filter.mp hi).2
      have names:tsupport (E₀.amplitude R i)=tsupport (patches i):=
        (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,names ▸ trueSupport⟩
    exact (Finset.card_le_card subset).trans (overlap (ob.symm x))
  let read := integerFeedbackStressRead (E₀.equation R observer).stress
  have all : ForcingJet J v O O (fun x => ∑ i, field i x)
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*cost) := ⟨smooth,smooth.of_le (by simp),total⟩
  have eq : (E₀.equation R observer).stress = tensor := (R observer.val).tensor_eq
  have source : ForcingJet J v O O (fun x => ∑ i, (rooms i).chartRead observer x)
      (‖read‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*cost)) := by
    refine ForcingJet.congr openO Subset.rfl (ForcingJet.linear openO Subset.rfl read all) ?_
    intro x hx
    rw [Function.comp_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(rooms i).same observer hx,(E₀.equation R observer).readGlobalMeanTensor_eq_fixedStressRead]
    <;> rfl
  simpa only [read,eq] using source.budget.2

set_option maxHeartbeats 12000000 in
/-- Feed the actual sigma-indexed grid to the aggregate recursion. Each
owner assembles one scalar table per slot before transporting to observers. -/
theorem ReachedGaussianPartition.registered_history_grid (step d : Pos) (β : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (t : E₀.registeredSheetIndex R step → ℝ)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d β x j})
    (w v : Pos) (bumps : E₀.PhysicalBumps R w) (one : (v:ℝ) ≤ 1) (J : ℕ)
    (fee : ℝ) (nn : 0 ≤ fee)
    (paid : ∀ i : ↥E₀.labels, ∀ u u' : X,
      let O := (E₀.equation R i).domain
      ForcingJet J v O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val y u u')
        (fee * (‖u‖ * ‖u'‖))) (observer : ↥E₀.labels) :
    WeightedJetBound J v (E₀.equation R observer).domain
      (fun x => ∑ j, t j • (seed j).chartRead observer x)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
        (materialTensorPullbackPrice J (registeredNodeTransition site J)*(fee*registeredNodeAssemblyPrice n)))) := by
  let room := fun i : ↥E₀.labels => E₀.registeredAggregateTarget R
    (fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) => seed ⟨i,l⟩) (fun l => t ⟨i,l⟩)
  have gone (i : ↥E₀.labels) : (room i).registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ := by
    intro o z hz hx
    simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
      Fin.sum_univ_one,one_smul]
    apply Finset.sum_eq_zero
    intro l _
    rw [off ⟨i,l⟩ o z hz (fun h => hx h.1),smul_zero]
  have mat (i) : WeightedJetBound J v (E₀.equation R i).domain
      (chartTensorField (site.chart (owner i.val)) (room i).tensorField.val)
      (fee*registeredNodeAssemblyPrice n) := by
    let N := E₀.equation R i
    let field := fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) =>
      chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val
    have h := registered_aggregate_matrix field (fun l => t ⟨i,l⟩) N.domain N.openDomain J v fee nn (paid i)
    have eq : chartTensorField (site.chart (owner i.val)) (room i).tensorField.val =
        fun z => ∑ l, t ⟨i,l⟩ • field l z := by
      funext z
      simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
        Fin.sum_univ_one,one_smul,field]
    rw [eq]
    exact h.budget.2
  simp only [Fintype.sum_sigma]
  exact E₀.registered_history_initial R room gone w v bumps one J _
    (mul_nonneg nn (registered_node_assembly_nonneg _)) mat observer

set_option maxHeartbeats 18000000 in
/-- All positive history degrees inherit the price of the single aggregated seed.
There is no factor counting the lattice sites in the feedback recurrence. -/
theorem ReachedGaussianPartition.registered_history_price (order depth:ℕ) (initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let rows := fun k j => (targets j).registeredSignedStage R E₀ order k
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
    (∀i,WeightedJetBound depth v (O i) (fun z => ∑ j, coeff j • (targets j).chartRead i z) initial) →
    ∀k≤depth,∀i:↥E₀.labels,
      ForcingJet (depth-k) v (O i) (O i)
        (fun z => (v:ℝ)^k • ∑ j, coeff j • (rows k j).chartRead i z) (price k) ∧
      ∀a,ForcingJet (depth-k) v (O i) (O i)
        (fun z => (v:ℝ)^k * ∑ j, coeff j * (rows k j).densityRead R E₀ order 1 0 i a z)
        (sheet (depth-k)*max ‖(0:ℝ)‖ (price k)) := by
  intro O rows A ampFee sheet tensorFee reader price angular masses full «hull» ordinary gaussian initialJet
  let T := E₀.registeredAggregateTarget R targets coeff
  let stages := T.registeredSignedStage R E₀ order
  have start (i) : WeightedJetBound depth v (O i) ((stages 0).chartRead i) initial := by
    dsimp only [stages]
    rw [T.registered_signed_zero R E₀ order]
    exact initialJet i
  have all := T.registered_signed_source_jets R E₀ order depth initial w v within one bumps small
    count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number cut damping
    angular masses full «hull» ordinary gaussian start
  intro k hk i
  have regular : ContDiffOn ℝ ∞ (fun z => (v:ℝ)^k • (stages k).chartRead i z) (O i) :=
    (((stages k).smooth i).const_smul _).contDiffOn
  have agg : ForcingJet (depth-k) v (O i) (O i)
      (fun z => (v:ℝ)^k • (stages k).chartRead i z) (price k) :=
    ⟨regular,regular.of_le (by simp),(all k hk i).1⟩
  have source : ForcingJet (depth-k) v (O i) (O i)
      (fun z => (v:ℝ)^k • ∑ j, coeff j • (rows k j).chartRead i z) (price k) := by
    refine ForcingJet.congr (E₀.equation R i).openDomain Subset.rfl agg ?_
    intro z hz
    exact congrArg ((v:ℝ)^k • ·) (E₀.registered_history_sum R targets coeff order k i z hz).symm
  have raw : WeightedJetBound (depth-k) v (O i) ((R i.val).packet.templateRaw (slots i)) slow :=
    ⟨(ordinary i).1,fun l hl => (ordinary i).2 l (hl.trans (Nat.sub_le _ _))⟩
  exact ⟨source,E₀.registered_aggregate_density_price R (rows k) coeff order k i (slots i)
    count (number i) M₀ γ hγ (depth-k) v one slow (price k) oneSlow (full i) («hull» i) raw source.budget.2⟩

#print axioms ReachedGaussianPartition.registered_history_sum
#print axioms ReachedGaussianPartition.registered_history_initial
#print axioms ReachedGaussianPartition.registered_history_price

private theorem registered_joint_polynomial_floor {p : ℕ} {gain w d : ℝ}
    (hg : 1 ≤ gain) (hw : 0 < w) (hd : 0 ≤ d) (within : d ≤ w)
    (early : Fin p → ℝ) (cost : d/w*(∑ s, |early s|) ≤ 1/2)
    (q : ℕ → ℝ) (head : gain ≤ q 0)
    (rows : ∀ s : Fin p, w^(s.val+1)*|q (s.val+1)| ≤ gain*early s) :
    gain/2 ≤ ∑ j : Fin (p+1), d^j.val * q j.val := by
  let ratio := d/w
  have one : ratio ≤ 1 := (div_le_one hw).mpr within
  have nn : 0 ≤ ratio := div_nonneg hd hw.le
  have gn := zero_le_one.trans hg
  have bound (s : Fin p) : |d^(s.val+1)*q (s.val+1)| ≤ ratio*(gain*|early s|) := by
    have power : ratio^(s.val+1) ≤ ratio := by
      rw [pow_succ]
      exact mul_le_of_le_one_left nn (pow_le_one₀ nn one)
    calc
      _ = ratio^(s.val+1)*(w^(s.val+1)*|q (s.val+1)|) := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd _)]
        dsimp only [ratio]
        rw [div_pow]
        field_simp [pow_ne_zero _ hw.ne']
      _ ≤ _ := mul_le_mul power ((rows s).trans (mul_le_mul_of_nonneg_left (le_abs_self _) gn))
        (by positivity) nn
  have total : |∑ s : Fin p, d^(s.val+1)*q (s.val+1)| ≤ gain/2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun s _ ↦ bound s)).trans ?_
    rw [←Finset.mul_sum,←Finset.mul_sum,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left cost gn).trans_eq (by ring)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  linarith only [head,(abs_le.mp total).1]

set_option maxHeartbeats 15000000 in
/-- The charged scalar is gain times the reserve in prices.1. Only the
normalized higher-degree tail is spent against the leading gain. -/
theorem ReachedGaussianPartition.registered_joint_fourth_floor {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) (order N deg count : ℕ)
    (degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β)
    (mass joint rate value cap γ slow : ℝ) (hr : 0 < rate) (hγ : 0 < γ) (B K : ℝ)
    (mpos : 1 ≤ mass) (oneSlow : 1 ≤ slow) :
    let a := site.amplitude
    let e := blockExponent stage
    let p := nativeGridFeedbackDepth n stage-520
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let h₀ := secondaryAmplitude a
    let d := Real.sqrt (h₀^e)
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := registeredFourthPrices tensor site.atlas geometry J count mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    a ≤ (exists_registered_fourth_threshold h tensor site.atlas geometry p N (deg+1) count par mass joint
      rate value cap γ slow hr hγ B K).choose →
    E₀.PhysicalBumps R w → d ≤ w →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds r rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ Z ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J w Z joint) →
    (∀ x : M, (R x).active ⊆ site.obs (owner x) ∧
      ∃ m : ℕ, ∃ f : Fin m ≃ Fin (R x).packet.count, m ≤ count ∧
        (∀ z ∈ (R x).active, ‖(R x).packet.templateRaw f z‖ ≤ cap) ∧
        (∀ z ∈ (R x).active, ∀ l : Fin m, ∀ u : X, ‖u‖ = 1 →
          let q := (R x).packet.templateRaw f z l
          ∃ j, γ/2 ≤ inner ℝ (q.2.1 (q.1 j)) u) ∧
        WeightedJetBound J w (R x).active ((R x).packet.templateRaw f) slow) →
    ∀ bill : ℝ, bill ≤ 1 →
    (∀ o z, z ∈ site.obs o → ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
      ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
        (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) bill) →
    (∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (gain⁻¹ • chartTensorField ob site.demand.val) ob.target) →
    ∀ i l (z : (E₀.equation R i).domain), gain/2 ≤
      E₀.actualStrength R order p scalar i l d z.val := by
  intro a e p J w gain h₀ d geometry prices scalar entry bumps within rooms raw bill cheap paid smooth
  have charge := registered_fourth_charges par site.positive site.small degree
  obtain ⟨tail,_⟩ := (exists_registered_fourth_threshold h tensor site.atlas geometry
    p N (deg+1) count par mass joint rate value cap γ slow hr hγ B K).choose_spec.2 a site.positive entry
  have fresh (o : L) (z : X) (hz : z ∈ site.obs o) :
      ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ (site.chart o).target ∧
        ForcingJet (quarticFeedbackSourceOrder N (nativeGridFeedbackDepth n stage) 2) w O {z}
          (gain⁻¹ • chartTensorField (site.chart o) site.demand.val) 1 := by
    obtain ⟨O,op,hit,sub,jet⟩ := paid o z hz
    exact ⟨O,op,hit,sub,jet.increase cheap⟩
  choose m keys data using fun i : ↥E₀.labels ↦ (raw i.val).2
  have plen : p ≤ J := by dsimp only [J]; omega
  have jets := E₀.registered_fourth_shared_jets R order p J _ count plen
    (fourthExitSlope_order n stage N).1 w bumps rate value mass joint cap (γ/2) slow gain 1 hr
    mpos (half_pos hγ) oneSlow charge.1 zero_le_one m keys (fun i ↦ (data i).1)
    (fun i ↦ (raw i.val).1) fresh smooth rooms (fun i ↦ (data i).2.1)
    (fun i ↦ (data i).2.2.1) (fun i ↦ (data i).2.2.2)
  have tail' : d/(w:ℝ)*(∑ s : Fin p, |prices.2.2 (s.val+1)|) ≤ 1/2 := by
    have eq : d/(w:ℝ) = a^(fourthExitSlope stage) := charge.2.1
    rw [eq]
    exact tail
  have gp : 0 < gain := one_pos.trans_le charge.1
  have first := E₀.registered_fourth_initial R order J _ scalar gain 1 gp zero_le_one
    (fourthExitSlope_order n stage N).1 w (fun i => (raw i.val).1) fresh smooth
  have leading := E₀.registered_fourth_initial_floor R order J count w cap (γ/2) gain
    (‖integerFeedbackStressRead tensor‖ * 1) (half_pos hγ) gp
    (mul_nonneg (norm_nonneg _) zero_le_one) m keys (fun i => (data i).1)
    (fun i => (data i).2.1) (fun i => (data i).2.2.1) first
  intro i l z
  rw [E₀.actualStrength_eq R order p scalar i l d z]
  let G := E₀.gaussian R order
  let stages := E₀.sharedTargets R order scalar
  let q := fun k => (stages k).intensities R E₀ k scalar i z
    ((G i).labels z l).1 ((G i).labels z l).2
  refine registered_joint_polynomial_floor charge.1 w.property (Real.sqrt_nonneg _) within
    (fun s : Fin p => prices.2.2 (s.val+1)) tail' q (leading i l z) ?_
  intro s
  have val := ((stages (s.val+1)).densityRead_spec R E₀ order (s.val+1) scalar i l).2 z
  have row : WeightedJetBound (J-(s.val+1)) w (E₀.equation R i).domain
      (fun y => (w:ℝ)^(s.val+1) •
        (stages (s.val+1)).densityRead R E₀ order (s.val+1) scalar i l y)
      (gain*prices.2.2 (s.val+1)) :=
    (jets.1 (s.val+1) ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 l
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (pow_nonneg w.property.le _),val,q] using
    row.2 0 (Nat.zero_le _) z.val z.property

#print axioms ReachedGaussianPartition.registered_joint_fourth_floor

/-- A single strict inequality suffices for all rows, even for zero fee. -/
theorem ReachedGaussianPartition.registered_joint_floor_budget
    (order p : ℕ) (scalar : ℝ) (d step : Pos) {gain : ℝ} (gp : 0 < gain)
    (lower : ∀ i a (z : (E₀.equation R i).domain),
      gain/2 ≤ E₀.actualStrength R order p scalar i a (d:ℝ) z.val) :
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p scalar i.1 (loc i).1 (d:ℝ) (c i)
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p scalar i a (d:ℝ) z.val) ∧
    ∀ fee : ℝ, fee < gain/4 → ∃ η : ℝ, 0 ≤ η ∧ η < 1/2 ∧ ∀ i : I₀, fee ≤ η * B i := by
  intro I₀ loc c B
  have pos := half_pos gp
  refine ⟨fun i a z => pos.trans_le (lower i a z),?_⟩
  intro fee cheap
  let η := max fee 0 / (gain/2)
  have nn : 0 ≤ η := div_nonneg (le_max_right _ _) pos.le
  have small : η < 1/2 := by
    apply (div_lt_iff₀ pos).mpr
    exact max_lt_iff.mpr ⟨by linarith only [cheap],by linarith only [gp]⟩
  refine ⟨η,nn,small,?_⟩
  intro i
  have mem : c i ∈ (E₀.equation R i.1).domain :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  have bound : gain/2 ≤ B i := lower i.1 (loc i).1 ⟨c i,mem⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound nn)
  rw [show η = max fee 0 / (gain/2) from rfl,div_mul_cancel₀ _ pos.ne']
  exact le_max_left _ _

#print axioms ReachedGaussianPartition.registered_joint_floor_budget

set_option maxHeartbeats 13000000 in
/-- Test the actual signed columns with arbitrary bounded coefficients.
The room price already controls the entire chart tensor. -/
theorem ReachedGaussianPartition.registered_joint_history_initial
    (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (old fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (J : ℕ) (w d : Pos) (bumps : E₀.PhysicalBumps R w) (one : (d:ℝ) ≤ 1)
    (C : ℝ) (start : E₀.RegisteredJointStart R order step atoms old fresh J d C) :
    let seed := fun j : E₀.registeredSheetIndex R step =>
      E₀.registeredSignedColumn R (atoms j.1 j.2) (old j.1 j.2) (fresh j.1 j.2)
    let initial := ‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice J (registeredNodeTransition site J)*C))
    ∀ t : E₀.registeredSheetIndex R step → ℝ, (∀ j, |t j| ≤ 1) →
    ∀ i : ↥E₀.labels, WeightedJetBound J d (E₀.equation R i).domain
      (fun z => ∑ j, t j • (seed j).chartRead i z) initial := by
  intro seed initial t ht observer
  let room := fun i : ↥E₀.labels => E₀.registeredAggregateTarget R
    (fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) => seed ⟨i,l⟩) (fun l => t ⟨i,l⟩)
  have read (i : ↥E₀.labels) (o : L) :
      chartTensorField (site.chart o) (room i).tensorField.val = fun z =>
        ∑ l, t ⟨i,l⟩ • ((atoms i l).diagonal (old i l) (site.chart o) z -
          (atoms i l).diagonal (fresh i l) (site.chart o) z) := by
    funext z
    simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
      Fin.sum_univ_one,one_smul,seed,E₀.registered_signed_column_read R,Pi.sub_apply]
  have gone (i : ↥E₀.labels) : (room i).registeredVanish R E₀ (tsupport (E₀.amplitude R i))ᶜ := by
    intro o z hz hx
    rw [read i o]
    apply Finset.sum_eq_zero
    intro l _
    rw [start.2.1 i l o z hz hx,smul_zero]
  have paid (i : ↥E₀.labels) : WeightedJetBound J d (E₀.equation R i).domain
      (chartTensorField (site.chart (owner i.val)) (room i).tensorField.val) C := by
    rw [read i (owner i.val)]
    exact start.2.2 i (fun l => t ⟨i,l⟩) (fun l => ht ⟨i,l⟩)
  simp only [Fintype.sum_sigma]
  exact E₀.registered_history_initial R room gone w d bumps one J C start.1 paid observer

#print axioms ReachedGaussianPartition.registered_joint_history_initial

private theorem registered_joint_sign_test {J : Type*} [Fintype J] (f : J → ℝ) {B : ℝ}
    (test : ∀ t : J → ℝ, (∀ j, |t j| ≤ 1) → |∑ j, t j * f j| ≤ B) :
    ∑ j, |f j| ≤ B := by
  let t := fun j => if 0 ≤ f j then (1:ℝ) else -1
  have paid := test t (by intro j; dsimp only [t]; split <;> simp)
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans paid)
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [t]
  split_ifs with h
  · rw [abs_of_nonneg h,one_mul]
  · rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

set_option maxHeartbeats 20000000 in
/-- Normalize the aggregate before the history recursion. All degrees use the
unit price. Closedness restores the exact initial factor even at zero. -/
theorem ReachedGaussianPartition.registered_joint_response_price
    (order depth q : ℕ) (enough : q ≤ depth) (initial : ℝ) (step : Pos)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (w d:{s:ℝ//0<s}) (within:(d:ℝ)≤w) (one:(d:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice 1 mass reader sheet tensorFee 0 depth
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let density := fun j m (i : I₀) =>
      ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth d K joint) →
    (∀ t : I₀ → ℝ, (∀ j, |t j| ≤ 1) → ∀ i, WeightedJetBound depth d (O i)
      (fun z => ∑ j, t j • (seed j).chartRead i z) initial) →
    ∀ i : I₀, ∑ j, |registeredSignedResponse q d density i j| ≤
      initial * (∑ m : Fin (q+1), sheet (depth-m.val) * max ‖(0:ℝ)‖ (price m.val)) := by
  intro O A ampFee sheet tensorFee reader price I₀ loc c density
  intro angular masses full «hull» ordinary gaussian tested i
  let bill := ∑ m : Fin (q+1), sheet (depth-m.val) * max ‖(0:ℝ)‖ (price m.val)
  let massRow := ∑ j, |registeredSignedResponse q d density i j|
  have nn : 0 ≤ initial := (tested (fun _ => 0) (by intro j; simp) i.1).1
  have closed : IsClosed {x : ℝ | massRow ≤ x * bill} :=
    isClosed_le continuous_const (continuous_id.mul continuous_const)
  have mem₀ : initial ∈ closure (Ioi initial) := by rw [closure_Ioi]; exact le_rfl
  change initial ∈ {x : ℝ | massRow ≤ x * bill}
  refine closure_minimal ?_ closed mem₀
  intro ε hε₀
  have fit : initial ≤ ε := (show initial < ε from hε₀).le
  have hε : 0 < ε := nn.trans_lt (show initial < ε from hε₀)
  change massRow ≤ ε * bill
  unfold massRow bill
  refine registered_joint_sign_test (registeredSignedResponse q d density i) ?_
  intro t ht
  let a := fun j => ε⁻¹ * t j
  have scaled (o : ↥E₀.labels) : WeightedJetBound depth d (O o)
      (fun z => ∑ j, a j • (seed j).chartRead o z) 1 := by
    let f := fun z => ∑ j, t j • (seed j).chartRead o z
    have sm : ContDiffOn ℝ ∞ f (O o) :=
      ((E₀.registeredAggregateTarget R seed t).smooth o).contDiffOn
    have base : ForcingJet depth d (O o) (O o) f initial :=
      ⟨sm,sm.of_le (by simp),tested t ht o⟩
    have amount : |ε⁻¹| * initial ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr hε),inv_mul_le_iff₀ hε,mul_one]
      exact fit
    have eq : (fun z => ∑ j, a j • (seed j).chartRead o z) = ε⁻¹ • f := by
      funext z
      simp only [a,f,Pi.smul_apply,Finset.smul_sum,mul_smul]
    rw [eq]
    exact ((ForcingJet.scale (E₀.equation R o).openDomain Subset.rfl ε⁻¹ base).increase amount).budget.2
  have jets := E₀.registered_history_price R seed a order depth 1 w d within one bumps small
    count rate value mass joint M₀ γ slow positive mpos hγ oneSlow m₀ slots number cut damping
    angular masses full «hull» ordinary gaussian scaled
  have rescale (f : I₀ → ℝ) : ε⁻¹ * |∑ j, t j * f j| = |∑ j, a j * f j| := by
    rw [← abs_of_pos (inv_pos.mpr hε),← abs_mul,Finset.mul_sum]
    simp only [a,mul_assoc]
  rw [← inv_mul_le_iff₀ hε,rescale (registeredSignedResponse q d density i)]
  have mem : c i ∈ O i.1 :=
    (E₀.buffer i.1.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (closedBall (R i.1.val).center (E₀.width i.1.val))
        (isCompact_closedBall _ _) step _).mp (loc i).2.property)
  simp only [registeredSignedResponse,mul_neg,Finset.sum_neg_distrib,abs_neg,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro m _
  have h := ((jets m.val ((Nat.le_of_lt_succ m.isLt).trans enough) i.1).2 (loc i).1).budget.2.2
    0 (Nat.zero_le _) (c i) mem
  rw [show (∑ j, a j * ((d:ℝ)^m.val * density j m.val i)) =
      (d:ℝ)^m.val * ∑ j, a j * density j m.val i by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h

#print axioms ReachedGaussianPartition.registered_joint_response_price

set_option maxHeartbeats 30000000 in
/-- The uniform price of the signed histories pays for the simultaneous
positive reweighting at the actual width and its normal mean. -/
theorem ReachedGaussianPartition.registered_joint_signed_upgrade (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p q : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (depth : ℕ) (enough : q ≤ depth) (w d : Pos) (within : (d:ℝ) ≤ w)
    (bumps : E₀.PhysicalBumps R w) (roomCost : ℝ)
    (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    {η : ℝ} (small : η < 1/2) :
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i (d:ℝ) step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let B := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 (d:ℝ) (c i)
    let seed := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (frozen j.1 j.2) (prim j.1 j.2)
    let Hⱼ := fun j => (seed j).registeredSignedStage R E₀ order
    let density := fun j m (i : I₀) => (Hⱼ j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i)
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let initial := ‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (materialTensorPullbackPrice depth (registeredNodeTransition site depth)*roomCost))
    let price:=materialFeedbackPrice 1 mass reader sheet tensorFee 0 depth
    let fee := initial * ∑ m : Fin (q+1), sheet (depth-m.val) * max ‖(0:ℝ)‖ (price m.val)
    E₀.RegisteredJointStart R order step atoms frozen prim depth d roomCost →
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth d (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth d K joint) →
    (∀ i a (z : (E₀.equation R i).domain), 0 < E₀.actualStrength R order p C i a (d:ℝ) z.val) →
    (∀ i : I₀, fee ≤ η * B i) →
    ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
      (∀ i, u i ≤ 2) ∧
      (∀ i, u i * B i = B i + ∑ j, u j * (∑ m : Fin (q+1), (d:ℝ)^m.val * density j m.val i)) ∧
      ∃ P : I₀ → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M,
        (∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i)) ∧
        (∀ j m, E₀.PlacedMaterialGerms R order 1 0 (Hⱼ j m.val).tensorField (P j m)) ∧
        let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
          registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
        let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
        let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
        ∀ o : L,
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let base := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference combined.field)
          let prior := fun y (i : I₀) => (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
          let signed := fun j m y => ∑ i : I₀, (density j m i / B i) • prior y i
          let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), (d:ℝ)^l •
            ∑ i : ↥E₀.labels, chartTensorField ob ((Hⱼ j m).contribution R E₀ order 1 l 0 i).val y
          let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), (d:ℝ)^m.val •
            (signed j m.val y - poly j m.val y)
          EqOn (changed - base + strain) residual ob.target ∧
          ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - base + strain) ob.target)
            (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
  intro frozen I₀ loc c B seed Hⱼ density O A ampFee sheet tensorFee reader initial price fee
  intro start angular masses full «hull» ordinary gaussian floor budget
  have one : (d:ℝ) ≤ 1 := within.trans bumps.choose_spec.1
  have tested := E₀.registered_joint_history_initial R order step atoms frozen prim depth w d
    bumps one roomCost start
  have row := E₀.registered_joint_response_price R order depth q enough initial step seed
    w d within one bumps site.smallScale count rate value mass joint M₀ γ slow positive mpos hγ
    oneSlow m₀ slots number cut damping angular masses full «hull» ordinary gaussian tested
  exact E₀.registered_signed_upgrade_at R order step atoms prim p q C par band (d:ℝ) small
    floor (fun i => (row i).trans (budget i))

#print axioms ReachedGaussianPartition.registered_joint_signed_upgrade

end AggregateSignedHistory

end ObserverNodePrices
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
