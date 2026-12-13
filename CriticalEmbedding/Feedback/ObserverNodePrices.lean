import CriticalEmbedding.Feedback.GaugeNodeBudget
import CriticalEmbedding.Feedback.SignedColumnScale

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

private def observerNodeSlot (f:Fin n×Fin n→ℝ) : ChartForm X :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

private theorem observerNodeSlot_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    observerNodeSlot f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [observerNodeSlot,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

private def observerNodeAssembler : (Fin n×Fin n→ℝ)→L[ℝ]ChartForm X :=
  LinearMap.toContinuousLinearMap {
    toFun:=observerNodeSlot
    map_add':=by
      intro a b
      apply signedChartSlots
      intro i j
      simp only [ContinuousLinearMap.add_apply,observerNodeSlot_read,Pi.add_apply]
    map_smul':=by
      intro c a
      apply signedChartSlots
      intro i j
      simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,observerNodeSlot_read,Pi.smul_apply,
        smul_eq_mul] }

def registeredNodeAssemblyPrice (n : ℕ) : ℝ :=
  ‖observerNodeAssembler (n:=n)‖ *
    ∑ a : Fin n × Fin n, ‖nativeSlotBasis n a.1‖ * ‖nativeSlotBasis n a.2‖

theorem registered_node_assembly_nonneg (n : ℕ) : 0 ≤ registeredNodeAssemblyPrice n :=
  mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem observerNativeRead (T : FixedGaussianMaterial site) {Θ : Type*}
    (F : GlobalSamplingPrimary Θ n M) (θ : Θ) (amp : ℝ)
    (fr : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (fi : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (e : OpenPartialHomeomorph M X) (eq : T.chart = e)
    (y : X) (hy : y ∈ e.target) (u v : X) :
    F.chartMean e θ y u v = amp^2 * registeredNativeGram T y u v := by
  subst e
  have atlas : T.chart ∈ IsManifold.maximalAtlas IM ∞ M := signedObserverAtlas (site:=site) T.source
  have h := registered_slot_pull T F θ amp fr fi T.chart atlas y hy (T.chart.map_target hy) u v
  have germ : (T.chart : M → X) ∘ (T.chart.symm : X → M) =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (T.chart.open_target.mem_nhds hy) (fun x hx => T.chart.right_inv hx)
  change F.chartMean T.chart θ y u v = amp^2 * registeredNativeGram T
    (T.chart (T.chart.symm y)) (fderiv ℝ ((T.chart : M → X) ∘ T.chart.symm) y u)
      (fderiv ℝ ((T.chart : M → X) ∘ T.chart.symm) y v) at h
  rw [germ.fderiv_eq (𝕜:=ℝ),fderiv_id,T.chart.right_inv hy] at h
  exact h

set_option maxHeartbeats 9000000 in
private theorem observerNativeMatrix (T U : FixedGaussianMaterial site)
    (src : U.source = T.source) {Θ : Type*} (F G : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (amp : ℝ)
    (fr : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (fi : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (gr : G.realPosition θ = amp • U.onManifold U.nativeReal)
    (gi : G.imagPosition θ = amp • U.onManifold U.nativeImag)
    (J : ℕ) (d : Pos) (fee : ℝ) (nn : 0 ≤ fee)
    (jet : ∀ u v : X,
      ForcingJet J d univ univ
        ((fun y => registeredNativeGram T y u v) - (fun y => registeredNativeGram U y u v))
        ((d:ℝ)^2 * fee * (‖u‖ * ‖v‖))) :
    WeightedJetBound J d T.chart.target (F.chartMean T.chart θ - G.chartMean T.chart θ)
      (amp^2 * (d:ℝ)^2 * fee * registeredNodeAssemblyPrice n) := by

  classical
  let e := T.chart
  let b := nativeSlotBasis n
  let f := fun a : Fin n × Fin n => (fun y => registeredNativeGram T y (b a.1) (b a.2)) -
    (fun y => registeredNativeGram U y (b a.1) (b a.2))
  let c := fun a : Fin n × Fin n => ‖b a.1‖ * ‖b a.2‖
  let price := (d:ℝ)^2 * fee * ∑ a, c a
  have cn (a) : 0 ≤ c a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have pn : 0 ≤ price := mul_nonneg (mul_nonneg (sq_nonneg _) nn) (Finset.sum_nonneg fun a _ => cn a)
  have per (a : Fin n × Fin n) : ForcingJet J d univ univ (f a) price := by
    apply (jet (b a.1) (b a.2)).increase
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => cn i) (Finset.mem_univ a))
      (mul_nonneg (sq_nonneg _) nn)
  have regular (a) : ContDiffOn ℝ ∞ (f a) univ := (per a).smooth
  have family := weighted_jet_finite_family f isOpen_univ regular Subset.rfl d J price pn
    (fun a => (per a).budget.2)
  let slot := fun y a => f a y
  let g := observerNodeAssembler (n:=n) ∘ slot
  have raw := weighted_jet_linear_image observerNodeAssembler slot isOpen_univ
    (contDiffOn_pi.mpr regular) Subset.rfl d J le_rfl family
  have sm : ContDiffOn ℝ ∞ g univ :=
    observerNodeAssembler.contDiff.comp_contDiffOn (contDiffOn_pi.mpr regular)
  have full : ForcingJet J d univ univ g (‖observerNodeAssembler (n:=n)‖ * price) :=
    ⟨sm,sm.of_le (by simp),raw⟩
  have scaled := ForcingJet.scale isOpen_univ (Subset.rfl : (univ : Set X) ⊆ univ) (amp^2) full
  rw [abs_of_nonneg (sq_nonneg amp)] at scaled
  have eq : EqOn (F.chartMean e θ - G.chartMean e θ) (amp^2 • g) e.target := by
    intro y hy
    apply signedChartSlots
    intro p q
    rw [Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
      observerNativeRead T F θ amp fr fi e rfl y hy,
      observerNativeRead U G θ amp gr gi e (congrArg site.chart src) y hy,← mul_sub]
    change _ = amp^2 * observerNodeSlot (slot y) (b p) (b q)
    rw [observerNodeSlot_read] <;> rfl
  have cost : amp^2 * (d:ℝ)^2 * fee * registeredNodeAssemblyPrice n =
      amp^2 * (‖observerNodeAssembler (n:=n)‖ * price) := by
    dsimp only [registeredNodeAssemblyPrice,price,c,b]
    ring
  rw [cost]
  refine ⟨scaled.budget.2.1,?_⟩
  intro k hk y hy
  rw [((eq.eventuallyEq_of_mem (e.open_target.mem_nhds hy)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact scaled.budget.2.2 k hk y (mem_univ _)


def registeredNodeTransition (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (J : ℕ) : ℝ :=
  (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun i => (site.closed i).isCompact) site.inside (J+1)).choose

def registeredNodeObserverPrice (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (J : ℕ) : ℝ :=
  materialTensorPullbackPrice J (registeredNodeTransition site J) * registeredNodeAssemblyPrice n

theorem registered_node_observer_nonneg (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (J : ℕ) :
    0 ≤ registeredNodeObserverPrice site J := by
  have nn : 0 ≤ registeredNodeTransition site J :=
    zero_le_one.trans (compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart
      site.window (fun i => (site.closed i).isCompact) site.inside (J+1)).choose_spec.1
  apply mul_nonneg _ (registered_node_assembly_nonneg _)
  dsimp only [materialTensorPullbackPrice]
  positivity

set_option maxHeartbeats 13000000 in
/-- Pull the old-minus-new tensor through the actual covariant chart
transition. The price is common to all rooms and all spatial nodes. -/
theorem registered_node_observer (T U : FixedGaussianMaterial site)
    (src : U.source = T.source) (body : U.body = T.body) {Θ : Type*} (F G : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (amp : ℝ)
    (fr : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (fi : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (gr : G.realPosition θ = amp • U.onManifold U.nativeReal)
    (gi : G.imagPosition θ = amp • U.onManifold U.nativeImag)
    (J : ℕ) (d : Pos) (one : (d:ℝ) ≤ 1) (fee : ℝ) (nn : 0 ≤ fee)
    (jet : ∀ u v : X,
      ForcingJet J d univ univ
        ((fun y => registeredNativeGram T y u v) - (fun y => registeredNativeGram U y u v))
        ((d:ℝ)^2 * fee * (‖u‖ * ‖v‖)))
    (o : L) (O : Set X) (op : IsOpen O) (inside : O ⊆ CenteredGaussianMenu.sourceInterior site o) :
    let ob := site.chart o
    ForcingJet J d O O (F.chartMean ob θ - G.chartMean ob θ)
      (amp^2 * (d:ℝ)^2 * fee * registeredNodeObserverPrice site J) := by
  intro ob
  let e := T.chart
  let g := (e : M → X) ∘ (ob.symm : X → M)
  let Ω := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  let V := F.chartMean e θ - G.chartMean e θ
  let W := F.chartMean ob θ - G.chartMean ob θ
  let tr := compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun i => (site.closed i).isCompact) site.inside (J+1)
  have he : e ∈ maximalAtlas IM ∞ M := signedObserverAtlas (site:=site) T.source
  have ho := signedObserverAtlas (site:=site) o
  have domain : O ⊆ ob.target := fun _ h => (interior_subset (inside h)).1
  have sw : ContDiffOn ℝ ∞ W O :=
    ((F.chartMean_smooth ob ho θ).sub (G.chartMean_smooth ob ho θ)).mono domain
  have sv : ContDiffOn ℝ ∞ V e.target := (F.chartMean_smooth e he θ).sub (G.chartMean_smooth e he θ)
  have paid := observerNativeMatrix T U src F G θ amp fr fi gr gi J d fee nn jet
  have cost : amp^2 * (d:ℝ)^2 * fee * registeredNodeObserverPrice site J =
      materialTensorPullbackPrice J (registeredNodeTransition site J) *
        (amp^2 * (d:ℝ)^2 * fee * registeredNodeAssemblyPrice n) := by
    unfold registeredNodeObserverPrice
    ring
  have cap : 0 ≤ amp^2 * (d:ℝ)^2 * fee * registeredNodeObserverPrice site J :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) nn) (registered_node_observer_nonneg _ _)
  refine ⟨sw,sw.of_le (by simp),cap,?_⟩
  intro k hk z hz

  by_cases hit : ob.symm z ∈ T.chart.symm '' T.body
  · have active : ob.symm z ∈ e.source := by
      obtain ⟨y,hy,eq⟩ := hit
      exact eq ▸ T.chart.map_target (T.target hy)
    have here : z ∈ Ω := ⟨domain hz,active⟩
    have opened : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
    have sg : ContDiffOn ℝ ∞ g Ω := maximalTransition_contDiffOn he ho
    have bounds (l : ℕ) (lo : 1 ≤ l) (hi : l ≤ J+1) :
        ‖iteratedFDeriv ℝ l g z‖ ≤ (registeredNodeTransition site J)^l :=
      tr.choose_spec.2 T.source o (site.center T.source) (site.center o) site.scale site.smallScale
        l lo hi z here.1 ⟨T.window hit,(interior_subset (inside hz)).2⟩
    have atSource : WeightedJetBound J d {g z} V
        (amp^2 * (d:ℝ)^2 * fee * registeredNodeAssemblyPrice n) := by
      refine ⟨paid.1,?_⟩
      intro l hl y hy
      rw [mem_singleton_iff.mp hy]
      exact paid.2 l hl (g z) (e.map_source active)
    have pulled := material_tensor_pullback_point_price g V opened e.open_target sg sv z here
      (e.map_source active) d one J tr.choose_spec.1 atSource bounds
    have «near» : W =ᶠ[𝓝 z] (fun y => (V (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)) := by
      filter_upwards [opened.mem_nhds here] with y hy
      have pull (H : GlobalSamplingPrimary Θ n M) : H.chartMean ob θ y =
          (H.chartMean e θ (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y) := by
        unfold GlobalSamplingPrimary.chartMean
        rw [chartTensorField_eq_maximalCoordinates,chartTensorField_eq_maximalCoordinates]
        exact maximalTensorCoordinates_transition he ho _ hy.1 hy.2
      change F.chartMean ob θ y - G.chartMean ob θ y = _
      rw [pull,pull] <;> ext u v <;> rfl
    rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,cost]
    exact pulled.2 k hk z (mem_singleton _)
  · have outside : ∀ᶠ y in 𝓝 z, ob.symm y ∉ T.chart.symm '' T.body :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds (domain hz))).preimage_mem_nhds
        (T.closedBody.isOpen_compl.mem_nhds hit)
    have chart : U.chart = T.chart := congrArg site.chart src
    have dead : W =ᶠ[𝓝 z] (fun _ => (0 : ChartForm X)) := by
      filter_upwards [outside,ob.open_target.mem_nhds (domain hz)] with y off hy
      have gone : ob.symm y ∉ U.chart.symm '' U.body := by rwa [chart,body]
      change F.chartMean ob θ y - G.chartMean ob θ y = 0
      rw [registered_slot_off T F θ amp fr fi ob ho y hy off,
        registered_slot_off U G θ amp gr gi ob ho y hy gone,sub_zero]
    rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact cap

#print axioms registered_node_observer


set_option maxHeartbeats 9500000 in
/-- Remove the width square after transport. The angular weight in each
physical pair is charged once, with no lower bound on individual masses. -/
theorem ReachedGaussianPartition.registered_observer_seed
    (step d : Pos) (one : (d:ℝ) ≤ 1) (β : ℝ) (j : E₀.registeredSheetIndex R step)
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} (Q : OriginalAngularAtoms ν)
    (F G : GlobalSamplingPrimary Θ n M) (T U : Fin Q.count → FixedGaussianMaterial site)
    (jac strength : ℝ) (jp : 0 ≤ jac) (sp : 0 ≤ strength)
    (J : ℕ) (fee : ℝ) (nn : 0 ≤ fee) :
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let seed := E₀.registeredNormalizedColumn R d Q F G
    (∀ a, let amp := Real.sqrt jac * Real.sqrt (Q.weight a * strength)
      (U a).source = (T a).source ∧ (U a).body = (T a).body ∧ (T a).source = owner j.1.val ∧
      (T a).chart.symm '' (T a).body ⊆ tsupport (E₀.amplitude R j.1) ∧
      (∀ y ∈ (T a).body, ∀ k, |(y-c) k| ≤ (d:ℝ)*(3/site.amplitude^β)) ∧
      (Q.positions F).realPosition a = amp • (T a).onManifold (T a).nativeReal ∧
      (Q.positions F).imagPosition a = amp • (T a).onManifold (T a).nativeImag ∧
      (Q.positions G).realPosition a = amp • (U a).onManifold (U a).nativeReal ∧
      (Q.positions G).imagPosition a = amp • (U a).onManifold (U a).nativeImag ∧
      ∀ u v : X, ForcingJet J d univ univ
        ((fun y => registeredNativeGram (T a) y u v) - (fun y => registeredNativeGram (U a) y u v))
        ((d:ℝ)^2 * fee * (‖u‖ * ‖v‖))) →
    (∀ o : L, ∀ z ∈ (site.chart o).target,
      ¬ E₀.registeredFeedbackLive R step d β ((site.chart o).symm z) j →
      ∀ a : Fin Q.count, registeredGaugeSlotLoad F G (Q.point a) (site.chart o) z d ≤ 0) ∧
    ∀ i : ↥E₀.labels, ForcingJet J d (E₀.equation R i).domain (E₀.equation R i).domain (seed.chartRead i)
      (‖integerFeedbackStressRead tensor‖ * (ν.real univ *
        (jac * strength * fee * registeredNodeObserverPrice site J))) := by
  intro loc c seed fields
  let amp := fun a => Real.sqrt jac * Real.sqrt (Q.weight a * strength)
  constructor
  · intro o z hz dead a
    obtain ⟨src,bd,home,held,tight,fr,fi,gr,gi,_⟩ := fields a
    let ob := site.chart o
    have off : ob.symm z ∉ (T a).chart.symm '' (T a).body := by
      intro hit
      apply dead
      refine ⟨held hit,?_⟩
      obtain ⟨y,hy,eq⟩ := hit
      have back : site.chart (owner j.1.val) (ob.symm z) = y := by
        rw [← eq,← home]
        exact (T a).chart.right_inv ((T a).target hy)
      change ∀ k, |(site.chart (owner j.1.val) (ob.symm z)-c) k| ≤ _
      rw [back]
      exact tight y hy
    have gone : ob.symm z ∉ (U a).chart.symm '' (U a).body := by
      rw [show (U a).chart = (T a).chart from congrArg site.chart src,bd]
      exact off
    have atlas := signedObserverAtlas (site:=site) o
    apply le_of_mul_le_mul_left _ (Q.positive a)
    rw [← Q.registered_slot_mass,registeredGaugeSlotLoad,
      registered_slot_off (T a) (Q.positions F) a (amp a) fr fi ob atlas z hz off,
      registered_slot_off (U a) (Q.positions G) a (amp a) gr gi ob atlas z hz gone,
      sub_zero,norm_zero,zero_div,mul_zero]

  · intro i
    let N := E₀.equation R i
    let ob := site.chart (owner i.val)
    let cost := jac * strength * fee * registeredNodeObserverPrice site J
    have sub : N.domain ⊆ CenteredGaussianMenu.sourceInterior site (owner i.val) :=
      fun _ h => (R i.val).source (subset_closure h)
    have per (a : Fin Q.count) : ForcingJet J d N.domain N.domain
        (F.chartMean ob (Q.point a) - G.chartMean ob (Q.point a)) ((d:ℝ)^2 * cost) := by
      obtain ⟨src,bd,_,_,_,fr,fi,gr,gi,jet⟩ := fields a
      have observed := registered_node_observer (T a) (U a) src bd (Q.positions F) (Q.positions G)
        a (amp a) fr fi gr gi J d one fee nn jet (owner i.val) N.domain N.openDomain sub
      have bought := ForcingJet.scale N.openDomain (Subset.rfl : N.domain ⊆ N.domain) (Q.weight a)⁻¹ observed
      have same : |(Q.weight a)⁻¹| * ((amp a)^2 * (d:ℝ)^2 * fee * registeredNodeObserverPrice site J) =
          (d:ℝ)^2 * cost := by
        dsimp only [amp,cost]
        rw [abs_of_pos (inv_pos.mpr (Q.positive a)),mul_pow,Real.sq_sqrt jp,
          Real.sq_sqrt (mul_nonneg (Q.positive a).le sp)]
        field_simp [(Q.positive a).ne'] <;> ring
      rw [same] at bought
      apply ForcingJet.congr N.openDomain Subset.rfl bought
      intro y _
      have wt (B : GlobalSamplingPrimary Θ n M) :
          (Q.positions B).chartMean ob a y = Q.weight a • B.chartMean ob (Q.point a) y :=
        (B.select Q.point).chartMean_reweight Q.weight (fun l => (Q.positive l).le) ob a y
      change F.chartMean ob (Q.point a) y - G.chartMean ob (Q.point a) y =
        (Q.weight a)⁻¹ • ((Q.positions F).chartMean ob a y - (Q.positions G).chartMean ob a y)
      rw [wt,wt,← smul_sub,inv_smul_smul₀ (Q.positive a).ne']
    have initial := E₀.registered_normalized_start R d Q F G i J (fun _ => cost) per
    have eq : (E₀.equation R i).stress = tensor := (R i.val).tensor_eq
    simpa only [← Finset.sum_mul,Q.mass,eq] using initial

#print axioms ReachedGaussianPartition.registered_observer_seed

/-- The native kernel contains no intensity and no reciprocal intensity.
The two arguments are the actual center and the normalized offset. -/
def ReachedGaussianPartition.registeredFineKernel
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (T : FixedGaussianMaterial site) (w u v : X) : ℝ :=
      let G := E₀.gaussian R order i
      let A := R i.val
      let field := A.packet.original a
      let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
      let m := (G.menu a).mark θ ((d:ℝ),z)
      let ξ := m.frequency
      let b := field.angular.right pt
      let lift := registeredSlowColumn (site:=site) (owner i.val) z
      let C := fun k => lift (b k)
      let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
      let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
      let a₀ := registeredGaugeSignal m T.cutoff false
      let a₁ := registeredGaugeSignal m T.cutoff true
      let P := registeredGaugeProfile a₀ a₁ d (C 0) (C 1) L₀ L₁
      let «D» := registeredGaugeProfile a₁ (-a₀) d (C 0) (C 1) L₀ L₁
      (-registeredGaugeCorrection P «D» ξ d w u v)

set_option maxHeartbeats 18000000 in
/-- Cancel the receiving intensity on the original physical column.
Both positions use the same atom, so the square roots give exactly the
sheet intensity before a derivative is taken. -/
theorem ReachedGaussianPartition.registered_normalized_mass
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredActualGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
      let Q := atoms i l
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step l
      let B := E₀.actualStrength R order p scalar i a d z
      let seed := E₀.registeredNormalizedColumn R d Q frozen (prim i l)
      let e := site.chart (owner i.val)
      0 < B →
      ∃ T : Fin Q.count → FixedGaussianMaterial site,
        ∀ t mass : ℝ, t * B = mass → ∀ y ∈ e.target, ∀ u v : X,
          t * chartTensorField e seed.tensorField.val y u v =
            jac * ((R i.val).packet.density a:ℝ) * mass *
              ∑ j, Q.weight j * E₀.registeredFineKernel R order i a z d (Q.point j) (T j)
                (GaussianPrimary.offset z d y) u v := by
  intro Q loc a z d jac frozen B seed e pos
  obtain ⟨T,U,_,fields,identity⟩ := grid i l
  refine ⟨T,?_⟩
  intro t mass scale y hy u v
  let ρ := ((R i.val).packet.density a:ℝ)
  let strength := ρ * max 0 B
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have rp : 0 ≤ ρ := ((R i.val).packet.density a).property
  have sp : 0 ≤ strength := mul_nonneg rp (le_max_left _ _)
  have per (j : Fin Q.count) :
      t * (((d:ℝ)^2)⁻¹ * ((Q.positions frozen).chartMean e j y u v -
        (Q.positions (prim i l)).chartMean e j y u v)) =
      jac * ρ * mass * (Q.weight j * E₀.registeredFineKernel R order i a z d (Q.point j) (T j)
        (GaussianPrimary.offset z d y) u v) := by
    let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
    obtain ⟨src,_,home,_,_,fr,fi,gr,gi,_⟩ := fields j
    have chart : (T j).chart = e := congrArg site.chart home
    have chartU : (U j).chart = e := (congrArg site.chart src).trans chart
    have first := observerNativeRead (T j) (Q.positions frozen) j amp fr fi e chart y hy u v
    have second := observerNativeRead (U j) (Q.positions (prim i l)) j amp gr gi e chartU y hy u v
    obtain ⟨_,_,_,_,_,_,_,_,gram,_⟩ := identity j
    have changeGram : registeredNativeGram (U j) y u v = registeredNativeGram (T j) y u v -
        (d:ℝ)^2 * E₀.registeredFineKernel R order i a z d (Q.point j) (T j)
          (GaussianPrimary.offset z d y) u v := by
      dsimp only [ReachedGaussianPartition.registeredFineKernel]
      rw [mul_neg,sub_neg_eq_add]
      exact gram y u v
    have square : amp^2 = jac * (Q.weight j * (ρ * B)) := by
      dsimp only [amp]
      rw [mul_pow,Real.sq_sqrt jp,Real.sq_sqrt (mul_nonneg (Q.positive j).le sp)]
      dsimp only [strength]
      rw [max_eq_right pos.le]
    rw [first,second,changeGram,square,← scale]
    field_simp [d.property.ne'] <;> ring
  dsimp only [seed]
  rw [E₀.registered_normalized_read R d Q frozen (prim i l) e]
  simp only [Pi.smul_apply,Pi.sub_apply,OriginalAngularAtoms.diagonal,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => per j

#print axioms ReachedGaussianPartition.registered_normalized_mass

/-- A single center and offset kernel for a whole sheet. The angular
measure can still be sampled differently at each lattice site. -/
def ReachedGaussianPartition.registeredCommonKernel
    (order : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (z : X) (d : Pos) (θ : (R i.val).packet.commonBody)
    (τ : ℝ) (w u v : X) : ℝ :=
      let G := E₀.gaussian R order i
      let A := R i.val
      let field := A.packet.original a
      let pt := (z,field.offset z + A.packet.samplingRadius • (A.packet.key a θ).val)
      let m := (G.menu a).mark θ ((d:ℝ),z)
      let ξ := m.frequency
      let b := field.angular.right pt
      let lift := registeredSlowColumn (site:=site) (owner i.val) z
      let C := fun k => lift (b k)
      let L₀ := registeredGaugeSlope ξ (b 0) (C 0) (lift ξ)
      let L₁ := registeredGaugeSlope ξ (b 1) (C 1) (lift ξ)
      let cutoff := fun y : X => materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
        (z+(d:ℝ) • y) * (R i.val).ground.cut (τ • y)
      let a₀ := registeredGaugeSignal m cutoff false
      let a₁ := registeredGaugeSignal m cutoff true
      let P := registeredGaugeProfile a₀ a₁ d (C 0) (C 1) L₀ L₁
      let «D» := registeredGaugeProfile a₁ (-a₀) d (C 0) (C 1) L₀ L₁
      (-registeredGaugeCorrection P «D» ξ d w u v)

set_option maxHeartbeats 18000000 in
theorem ReachedGaussianPartition.registered_common_mass
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
      let Q := atoms i l
      let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
      let a := loc.1
      let z := physicalLatticeSite (step:ℝ) loc.2.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step l
      let B := E₀.actualStrength R order p scalar i a d z
      let seed := E₀.registeredNormalizedColumn R d Q frozen (prim i l)
      let e := site.chart (owner i.val)
      0 < B →
        ∀ t mass : ℝ, t * B = mass → ∀ y ∈ e.target, ∀ u v : X,
          t * chartTensorField e seed.tensorField.val y u v =
            jac * ((R i.val).packet.density a:ℝ) * mass *
              ∑ j, Q.weight j * E₀.registeredCommonKernel R order i a z d (Q.point j) (site.amplitude^par.β)
                (GaussianPrimary.offset z d y) u v := by
  intro Q loc a z d jac frozen B seed e pos
  obtain ⟨T,U,cut,_,fields,identity⟩ := grid i l
  intro t mass scale y hy u v
  let ρ := ((R i.val).packet.density a:ℝ)
  let strength := ρ * max 0 B
  have jp : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  have rp : 0 ≤ ρ := ((R i.val).packet.density a).property
  have sp : 0 ≤ strength := mul_nonneg rp (le_max_left _ _)
  have per (j : Fin Q.count) :
      t * (((d:ℝ)^2)⁻¹ * ((Q.positions frozen).chartMean e j y u v -
        (Q.positions (prim i l)).chartMean e j y u v)) =
      jac * ρ * mass * (Q.weight j * E₀.registeredCommonKernel R order i a z d (Q.point j) (site.amplitude^par.β)
        (GaussianPrimary.offset z d y) u v) := by
    let amp := Real.sqrt jac * Real.sqrt (Q.weight j * strength)
    obtain ⟨src,_,home,_,_,fr,fi,gr,gi,_⟩ := fields j
    have chart : (T j).chart = e := congrArg site.chart home
    have chartU : (U j).chart = e := (congrArg site.chart src).trans chart
    have first := observerNativeRead (T j) (Q.positions frozen) j amp fr fi e chart y hy u v
    have second := observerNativeRead (U j) (Q.positions (prim i l)) j amp gr gi e chartU y hy u v
    obtain ⟨_,_,_,_,_,_,_,_,gram,_⟩ := identity j
    have oldGram : registeredNativeGram (U j) y u v = registeredNativeGram (T j) y u v -
        (d:ℝ)^2 * E₀.registeredFineKernel R order i a z d (Q.point j) (T j)
          (GaussianPrimary.offset z d y) u v := by
      dsimp only [ReachedGaussianPartition.registeredFineKernel]
      rw [mul_neg,sub_neg_eq_add]
      exact gram y u v
    have changeGram : registeredNativeGram (U j) y u v = registeredNativeGram (T j) y u v -
        (d:ℝ)^2 * E₀.registeredCommonKernel R order i a z d (Q.point j) (site.amplitude^par.β)
          (GaussianPrimary.offset z d y) u v := by
      dsimp only [ReachedGaussianPartition.registeredFineKernel] at oldGram
      rw [cut j] at oldGram
      exact oldGram
    have square : amp^2 = jac * (Q.weight j * (ρ * B)) := by
      dsimp only [amp]
      rw [mul_pow,Real.sq_sqrt jp,Real.sq_sqrt (mul_nonneg (Q.positive j).le sp)]
      dsimp only [strength]
      rw [max_eq_right pos.le]
    rw [first,second,changeGram,square,← scale]
    field_simp [d.property.ne'] <;> ring
  dsimp only [seed]
  rw [E₀.registered_normalized_read R d Q frozen (prim i l) e]
  simp only [Pi.smul_apply,Pi.sub_apply,OriginalAngularAtoms.diagonal,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => per j

#print axioms ReachedGaussianPartition.registered_common_mass

/-- Reindex the installed columns on one physical sheet. -/
theorem ReachedGaussianPartition.registered_common_sheet
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) (u v : X) :
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun m : ↥S₀ => Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let jac := ((step:ℝ)/(d:ℝ))^n
      let e := site.chart (owner i.val)
      let Q := fun m : ↥S₀ => atoms i (idx m)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step
      let seed := fun m : ↥S₀ => E₀.registeredNormalizedColumn R d (Q m) (frozen (idx m)) (prim i (idx m))
      let B := fun m : ↥S₀ => E₀.actualStrength R order p scalar i a d (c m)
      ∀ (t : ↥S₀ → ℝ) (mass : X → ℝ), (∀ m, 0 < B m) → (∀ m, t m * B m = mass (c m)) →
      ∀ m : ↥S₀, ∀ y ∈ e.target,
        t m * chartTensorField e (seed m).tensorField.val y u v =
          jac * (((R i.val).packet.density a:ℝ) * mass (c m) *
            ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
              ((Q m).point j) (site.amplitude^par.β) (siteOffset d y (c m)) u v) := by
  intro K S₀ idx c d jac e Q frozen seed B t mass pos scale m y hy
  have h := E₀.registered_common_mass R order p scalar step atoms par band prim F grid i (idx m)
  have hi : (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm (idx m) = (a,m) :=
    Equiv.symm_apply_apply _ _
  simp only [hi] at h
  simpa only [mul_assoc] using h (pos m) (t m) (mass (c m)) (scale m) y hy u v

/-- Aggregate actual history targets at a fixed degree. -/
def ReachedGaussianPartition.registeredAggregateTarget {I : Type*} [Fintype I]
    (targets : I → ReachedGaussianTarget R E₀) (coeff : I → ℝ) : ReachedGaussianTarget R E₀ where
  tensorField := materialTensorSum 1 (fun j =>
    materialTensorSum (coeff j) (fun _ : Fin 1 => (targets j).tensorField))
  chartRead := fun i z => ∑ j, coeff j • (targets j).chartRead i z
  smooth := fun i => ContDiff.sum (fun j _ => ((targets j).smooth i).const_smul _)
  same := by
    intro i z hz
    have per (j) := (targets j).same i hz
    simp only [per,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
      Function.comp_apply,gaugeTensorSumChart,Fin.sum_univ_one,one_smul,map_sum,map_smul]

/-- Reconstruct the coarse tensor after summation, without summing the
norms of the individual normalized columns. -/
theorem registered_aggregate_matrix {I : Type*} [Fintype I]
    (fields : I → X → ChartForm X) (coeff : I → ℝ)
    (O : Set X) (op : IsOpen O) (J : ℕ) (w : Pos) (fee : ℝ) (nn : 0 ≤ fee)
    (jet : ∀ u v : X, ForcingJet J w O O
      (fun y => ∑ l, coeff l * fields l y u v) (fee * (‖u‖ * ‖v‖))) :
    ForcingJet J w O O (fun y => ∑ l, coeff l • fields l y)
      (fee * registeredNodeAssemblyPrice n) := by
  classical
  let b := nativeSlotBasis n
  let f := fun (a : Fin n × Fin n) (y : X) => ∑ l, coeff l * fields l y (b a.1) (b a.2)
  let c := fun a : Fin n × Fin n => ‖b a.1‖ * ‖b a.2‖
  let price := fee * ∑ a, c a
  have cn (a) : 0 ≤ c a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have pn : 0 ≤ price := mul_nonneg nn (Finset.sum_nonneg fun a _ => cn a)
  have per (a : Fin n × Fin n) : ForcingJet J w O O (f a) price := by
    apply (jet (b a.1) (b a.2)).increase
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => cn i) (Finset.mem_univ a)) nn
  have regular (a) : ContDiffOn ℝ ∞ (f a) O := (per a).smooth
  have family := weighted_jet_finite_family f op regular Subset.rfl w J price pn
    (fun a => (per a).budget.2)
  let slot := fun y a => f a y
  have raw : ForcingJet J w O O slot price :=
    ⟨contDiffOn_pi.mpr regular,(contDiffOn_pi.mpr regular).of_le (by simp),family⟩
  have cost : fee * registeredNodeAssemblyPrice n = ‖observerNodeAssembler (n:=n)‖ * price := by
    dsimp only [registeredNodeAssemblyPrice,price,c,b]
    ring
  rw [cost]
  refine ForcingJet.congr op Subset.rfl (ForcingJet.linear op Subset.rfl observerNodeAssembler raw) ?_
  intro y _
  apply signedChartSlots
  intro p q
  change _ = observerNodeSlot (slot y) (b p) (b q)
  rw [observerNodeSlot_read]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  <;> rfl

theorem ReachedGaussianPartition.registered_aggregate_chart {I : Type*} [Fintype I]
    (targets : I → ReachedGaussianTarget R E₀) (coeff : I → ℝ)
    (i : ↥E₀.labels) (J j : ℕ) (w : Pos) (fee : ℝ) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    ForcingJet J w N.domain N.domain (fun z => (w:ℝ)^j •
      ∑ l, coeff l • chartTensorField e (targets l).tensorField.val z) fee →
    ForcingJet J w N.domain N.domain (fun z => (w:ℝ)^j •
      ∑ l, coeff l • (targets l).chartRead i z) (‖integerFeedbackStressRead N.stress‖*fee) := by
  intro N e paid
  refine ForcingJet.congr N.openDomain Subset.rfl
    (ForcingJet.linear N.openDomain Subset.rfl (integerFeedbackStressRead N.stress) paid) ?_
  intro z hz
  have per (l) := (targets l).same i hz
  simp only [per,(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,
    Function.comp_apply,map_smul,map_sum]
  <;> rfl

/-- The registered sheet price is paid once on the sum. -/
theorem ReachedGaussianPartition.registered_aggregate_density_price {I : Type*} [Fintype I]
    (targets : I → ReachedGaussianTarget R E₀) (coeff : I → ℝ)
    (order j:ℕ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (slow targetFee:ℝ) (oneSlow:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:X,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v (E₀.equation R i).domain ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v (E₀.equation R i).domain (fun z=>(v:ℝ)^j • (∑ l, coeff l • (targets l).chartRead i z)) targetFee) :
    let O:=(E₀.equation R i).domain
    let coefficient:=2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)
    ∀a:Fin (R i.val).packet.count,ForcingJet J v O O
      (fun z=>(v:ℝ)^j • (∑ l, coeff l * (targets l).densityRead R E₀ order 1 0 i a z))
      (coefficient*max ‖(0:ℝ)‖ targetFee) := by
  intro O coefficient a
  let agg := E₀.registeredAggregateTarget R targets coeff
  have price := agg.normalized_sheet_price R E₀ order j 0 i slots maxCount hm M₀ γ positive J v one
    slow targetFee oneSlow value margin rawPrice targetPrice a
  have sm : ContDiffOn ℝ ∞ (fun z => (v:ℝ)^j • agg.densityRead R E₀ order j 0 i a z) O :=
    ((agg.densityRead_spec R E₀ order j 0 i a).1.const_smul _).contDiffOn
  have paid : ForcingJet J v O O (fun z => (v:ℝ)^j • agg.densityRead R E₀ order j 0 i a z)
      (coefficient*max ‖(0:ℝ)‖ targetFee) := ⟨sm,sm.of_le (by simp),price⟩
  have eq : agg.densityRead R E₀ order j 0 i a =
      fun z => ∑ l, coeff l * (targets l).densityRead R E₀ order 1 0 i a z := by
    funext z
    simp [agg,ReachedGaussianPartition.registeredAggregateTarget,ReachedGaussianTarget.densityRead,
      SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,map_sum,map_smul,smul_eq_mul]
  rw [eq] at paid
  exact paid

#print axioms ReachedGaussianPartition.registered_common_sheet
#print axioms ReachedGaussianPartition.registered_aggregate_density_price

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

end AggregateSignedHistory

section RegisteredFineRoom

/-- The two integrals are taken before the lattice sum. The last test
uses the actual angular rule attached to each indexed node. -/
def ReachedGaussianPartition.RegisteredFineRoomSlotTests
    (order : ℕ) (step d w : Pos) (τ : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (J N : ℕ) (i : ↥E₀.labels)
    (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) (u v : X) : Prop :=
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let O := (E₀.equation R i).domain
      ∀ a : Fin (R i.val).packet.count, 0 ≤ center a ∧ 0 ≤ mixed a ∧
        let Q := fun m : ↥S₀ => atoms i (idx a m)
        let actual := fun (m : ↥S₀) (y : X) =>
          ((R i.val).packet.density a:ℝ) * mass a (c m) *
            ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
              ((Q m).point j) τ y u v
        ∃ (Z : Set X) (H : X × X → ℝ), IsCompact Z ∧ ContDiff ℝ ∞ H ∧
          (∀ z ∉ K, ∀ y, H (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H (z,y) = 0) ∧
          (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center a) ∧
          (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤
              mixed a) ∧
          ∀ m, ForcingJet J d O O (fun x =>
            actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))) (eps (a,m))

set_option maxHeartbeats 14000000 in
/-- A single observer slot of the true source room. Sum the signed
lattice first and then combine the finitely many label prices. -/
theorem ReachedGaussianPartition.registered_fine_room_slot
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (i : ↥E₀.labels)
    (t : E₀.registeredSheetIndex R step → ℝ) (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) :
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := (E₀.equation R i).domain
      let e := site.chart (owner i.val)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step
      let seed := fun l => E₀.registeredNormalizedColumn R d (atoms i l) (frozen l) (prim i l)
      let B := fun a (m : ↥S₀) => E₀.actualStrength R order p scalar i a d (c m)
      let jac := ((step:ℝ)/(d:ℝ))^n
      let C := (registered_fine_angular_price n J N enough).choose
      let cost := (∑ a, (center a + C * mixed a)) +
        |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j)
      (step:ℝ) ≤ d → (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) ≤ 1 →
      (∀ a m, 0 < B a m) → (∀ a m, t ⟨i,idx a m⟩ * B a m = mass a (c m)) →
      ∀ u v : X, E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps u v →
      ForcingJet J w O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField e (seed l).tensorField.val y u v) cost := by
  classical
  intro K S₀ idx c d O e frozen seed B jac C cost narrow fit pos scale u v tests
  let W := fun l (y : X) => t ⟨i,l⟩ * chartTensorField e (seed l).tensorField.val y u v
  let sheet := fun a (y : X) => ∑ m : ↥S₀, W (idx a m) y
  let ratio := (max 1 ((w:ℝ)/(d:ℝ)))^J
  let fee := fun a => (center a + C * mixed a) + |jac| * (ratio * ∑ m : ↥S₀, eps (a,m))
  have op : IsOpen O := (E₀.equation R i).openDomain
  have per (a) : ForcingJet J w O O (sheet a) (fee a) := by
    let Q := fun m : ↥S₀ => atoms i (idx a m)
    let actual := fun (m : ↥S₀) (y : X) =>
      ((R i.val).packet.density a:ℝ) * mass a (c m) *
        ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
          ((Q m).point j) (site.amplitude^par.β) y u v
    obtain ⟨ca,ma,Z,H,compact,sm,off,tail,slow,fast,angular⟩ := tests a
    have equal := E₀.registered_common_sheet R order p scalar step atoms par band prim F grid i a u v
      (fun m => t ⟨i,idx a m⟩) (mass a) (pos a) (scale a)
    have paid := (registered_fine_angular_price n J N enough).choose_spec.2
      K Z (isCompact_closedBall _ _) compact step d w narrow fit H sm off tail O
      (center a) (mixed a) ca ma
      slow fast op (fun m => W (idx a m)) actual (fun m => eps (a,m))
      (fun m y hy => equal m y ((E₀.equation R i).inside hy)) angular
    exact paid
  have total := ForcingJet.sum op (Subset.rfl : O ⊆ O) Finset.univ sheet fee (fun a _ => per a)
  have bill : (∑ a, fee a) = cost := by
    have split : (∑ j, eps j) = ∑ a, ∑ m : ↥S₀, eps (a,m) := Fintype.sum_prod_type eps
    dsimp only [fee,cost]
    rw [split,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] <;> rfl
  rw [bill] at total
  refine ForcingJet.congr op Subset.rfl total ?_
  intro y _
  let enum := Fintype.equivFin (E₀.chargedGridIndex R i step)
  change (∑ l, W l y) = ∑ a, sheet a y
  rw [← enum.sum_comp (fun l => W l y)]
  exact Fintype.sum_prod_type (fun j : Fin (R i.val).packet.count × ↥S₀ => W (enum j) y)

def ReachedGaussianPartition.RegisteredFineRoomTests
    (order : ℕ) (step d w : Pos) (τ : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (J N : ℕ) (i : ↥E₀.labels)
    (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) : Prop :=
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let O := (E₀.equation R i).domain
      ∀ a : Fin (R i.val).packet.count, 0 ≤ center a ∧ 0 ≤ mixed a ∧ ∀ u v : X,
        let normPair := ‖u‖ * ‖v‖
        let Q := fun m : ↥S₀ => atoms i (idx a m)
        let actual := fun (m : ↥S₀) (y : X) =>
          ((R i.val).packet.density a:ℝ) * mass a (c m) *
            ∑ j, (Q m).weight j * E₀.registeredCommonKernel R order i a (c m) d
              ((Q m).point j) τ y u v
        ∃ (Z : Set X) (H : X × X → ℝ), IsCompact Z ∧ ContDiff ℝ ∞ H ∧
          (∀ z ∉ K, ∀ y, H (z,y) = 0) ∧ (∀ y ∉ Z, ∀ z, H (z,y) = 0) ∧
          (∀ k ≤ J, ∀ x ∈ O, (w:ℝ)^k *
            (∫ y : X, ‖iteratedFDeriv ℝ k (fun t => H (t-(d:ℝ) • y,y)) x‖) ≤ center a * normPair) ∧
          (∀ k ≤ J, ∀ x ∈ O, (∑ j ∈ Finset.range (N+n+1+1),
            ∫ y, ‖iteratedFDeriv ℝ j (shiftedBanachSource (frozenSiteTensor H k) d x) y‖) ≤
              mixed a * normPair) ∧
          ∀ m, ForcingJet J d O O (fun x =>
            actual m (siteOffset d x (c m)) - H (c m,siteOffset d x (c m))) (eps (a,m) * normPair)

set_option maxHeartbeats 14000000 in
/-- A single observer slot of the true source room. Sum the signed
lattice first and then combine the finitely many label prices. -/
theorem ReachedGaussianPartition.registered_fine_room
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (i : ↥E₀.labels)
    (t : E₀.registeredSheetIndex R step → ℝ) (mass : Fin (R i.val).packet.count → X → ℝ)
    (center mixed : Fin (R i.val).packet.count → ℝ)
    (eps : E₀.chargedGridIndex R i step → ℝ) :
      let K := closedBall (R i.val).center (E₀.width i.val)
      let S₀ := physicalLatticeSites K (isCompact_closedBall _ _) step
      let idx := fun (a : Fin (R i.val).packet.count) (m : ↥S₀) =>
        Fintype.equivFin (E₀.chargedGridIndex R i step) (a,m)
      let c := fun m : ↥S₀ => physicalLatticeSite (step:ℝ) m.val
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let O := (E₀.equation R i).domain
      let e := site.chart (owner i.val)
      let frozen := E₀.chargedGridPrimary R order p scalar par band i d step
      let seed := fun l => E₀.registeredNormalizedColumn R d (atoms i l) (frozen l) (prim i l)
      let B := fun a (m : ↥S₀) => E₀.actualStrength R order p scalar i a d (c m)
      let jac := ((step:ℝ)/(d:ℝ))^n
      let C := (registered_fine_angular_price n J N enough).choose
      let cost := (∑ a, (center a + C * mixed a)) +
        |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j)
      (step:ℝ) ≤ d → (w:ℝ)/(d:ℝ) * ((step:ℝ)/(d:ℝ)) ≤ 1 →
      (∀ a m, 0 < B a m) → (∀ a m, t ⟨i,idx a m⟩ * B a m = mass a (c m)) →
      E₀.RegisteredFineRoomTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps →
      ∀ u v : X, ForcingJet J w O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField e (seed l).tensorField.val y u v) (cost * (‖u‖ * ‖v‖)) := by
  classical
  intro K S₀ idx c d O e frozen seed B jac C cost narrow fit pos scale tests u v
  let normPair := ‖u‖ * ‖v‖
  have nn : 0 ≤ normPair := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have sc : E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β) atoms J N i mass
      (fun a => center a * normPair) (fun a => mixed a * normPair) (fun j => eps j * normPair) u v :=
    fun a => ⟨mul_nonneg (tests a).1 nn,mul_nonneg (tests a).2.1 nn,(tests a).2.2 u v⟩
  have paid := E₀.registered_fine_room_slot R order p scalar step atoms par band prim F grid J N enough w i
    t mass (fun a => center a * normPair) (fun a => mixed a * normPair) (fun j => eps j * normPair)
    narrow fit pos scale u v sc
  have bill : cost * normPair =
      (∑ a, (center a * normPair + C * (mixed a * normPair))) +
      |jac| * ((max 1 ((w:ℝ)/(d:ℝ)))^J * ∑ j, eps j * normPair) := by
    dsimp only [cost]
    simp only [add_mul,Finset.sum_mul,mul_assoc]
  change ForcingJet J w O O _ (cost * normPair)
  rw [bill]
  exact paid

set_option maxHeartbeats 11000000 in
/-- Support follows from the same masked witness, independently of
the sign of the multiplier used in the finite history. -/
theorem ReachedGaussianPartition.registered_room_masked_off
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (j : E₀.registeredSheetIndex R step) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let frozen := E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2
      (E₀.registeredNormalizedColumn R d (atoms j.1 j.2) frozen (prim j.1 j.2)).registeredVanish R E₀
        {x | ¬ E₀.registeredFeedbackLive R step d par.β x j} := by
  intro d frozen
  let Q := atoms j.1 j.2
  let G := prim j.1 j.2
  let loc := (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
  let c := physicalLatticeSite (step:ℝ) loc.2.val
  let jac := ((step:ℝ)/(d:ℝ))^n
  let strength := ((R j.1.val).packet.density loc.1:ℝ) *
    max 0 (E₀.actualStrength R order p scalar j.1 loc.1 d c)
  obtain ⟨T,U,_,_,fields,_⟩ := grid j.1 j.2
  refine E₀.registered_normalized_off R step d par.β j Q frozen G ?_
  let amp := fun a => Real.sqrt jac * Real.sqrt (Q.weight a * strength)
  intro o z hz dead a
  obtain ⟨src,bd,home,held,tight,fr,fi,gr,gi,_⟩ := fields a
  let ob := site.chart o
  have off : ob.symm z ∉ (T a).chart.symm '' (T a).body := by
    intro hit
    apply dead
    refine ⟨held hit,?_⟩
    obtain ⟨y,hy,eq⟩ := hit
    have back : site.chart (owner j.1.val) (ob.symm z) = y := by
      rw [← eq,← home]
      exact (T a).chart.right_inv ((T a).target hy)
    change ∀ k, |(site.chart (owner j.1.val) (ob.symm z)-c) k| ≤ _
    rw [back]
    exact tight y hy
  have gone : ob.symm z ∉ (U a).chart.symm '' (U a).body := by
    rw [show (U a).chart = (T a).chart from congrArg site.chart src,bd]
    exact off
  have atlas := signedObserverAtlas (site:=site) o
  apply le_of_mul_le_mul_left _ (Q.positive a)
  rw [← Q.registered_slot_mass,registeredGaugeSlotLoad,
    registered_slot_off (T a) (Q.positions frozen) a (amp a) fr fi ob atlas z hz off,
    registered_slot_off (U a) (Q.positions G) a (amp a) gr gi ob atlas z hz gone,
    sub_zero,norm_zero,zero_div,mul_zero]

set_option maxHeartbeats 18000000 in
/-- Charge the sum of all angular errors only once. The input is a
per-label continuum estimate and an angular discrepancy at each original
site. An empty product of labels and sites requires neither estimate. -/
theorem ReachedGaussianPartition.registered_fine_grid_source
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (fine : x = blockExponent stage + 2*par.β)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (hw : (w:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    {b : Pos} (bumps : E₀.PhysicalBumps R b) (t : E₀.registeredSheetIndex R step → ℝ)
    (base loss target : ℝ) (nb : 0 ≤ base)
    (degree : ℕ) (high : (registered_fine_room_degree par J loss target).choose ≤ degree)
    (B radius : ℝ) (nn : 0 ≤ B) (nr : 0 ≤ radius) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cap := ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose
      let C := (registered_fine_angular_price n J N enough).choose
      let seed := fun j : E₀.registeredSheetIndex R step =>
        E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
          (E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2) (prim j.1 j.2)
      let fee := base + site.amplitude^target
      (step:ℝ) = (d:ℝ) * site.amplitude^par.β → site.amplitude ≤ (cap:ℝ) →
      (∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
        let idx := Fintype.equivFin (E₀.chargedGridIndex R i step)
        let c := fun j : E₀.chargedGridIndex R i step => physicalLatticeSite (step:ℝ) j.2.val
        let strength := fun j : E₀.chargedGridIndex R i step =>
          E₀.actualStrength R order p scalar i j.1 d (c j)
        ∃ (mass : Fin (R i.val).packet.count → X → ℝ)
          (center mixed : Fin (R i.val).packet.count → ℝ) (eps : E₀.chargedGridIndex R i step → ℝ),
          (∀ j, 0 < strength j) ∧ (∀ j, t ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
          E₀.RegisteredFineRoomTests R order step d w (site.amplitude^par.β) atoms J N i mass center mixed eps ∧
          (∑ a, (center a + C * mixed a)) ≤ base ∧
          (∑ j, eps j) ≤ B * site.amplitude^(-loss) * (radius * site.amplitude^par.β)^(degree+1)) →
      ∀ observer : ↥E₀.labels,
        WeightedJetBound J w (E₀.equation R observer).domain
          (fun y => ∑ j, t j • (seed j).chartRead observer y)
          (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
            (materialTensorPullbackPrice J (registeredNodeTransition site J)*(fee*registeredNodeAssemblyPrice n)))) := by
  classical
  intro d cap C seed fee hs entered rooms observer
  have hd : (d:ℝ) = Real.sqrt (site.amplitude^(blockExponent stage + 2*par.β)) := by
    change Real.sqrt (site.amplitude^x) = _
    rw [fine]
  obtain ⟨narrow,fit,angular⟩ :=
    ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose_spec
      site.amplitude site.positive site.small entered w d step hw hd hs
  have one : (w:ℝ) ≤ 1 := by
    rw [hw]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have fnn : 0 ≤ fee := add_nonneg nb (Real.rpow_pos_of_pos site.positive _).le
  refine E₀.registered_history_grid R step d par.β seed t
    (fun j => E₀.registered_room_masked_off R order p scalar step atoms par band prim F grid j)
    b w bumps one J fee fnn ?_ observer
  intro i u v O
  have np : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  by_cases present : Nonempty (E₀.chargedGridIndex R i step)
  · obtain ⟨mass,center,mixed,eps,pos,scale,tests,bulk,err⟩ := rooms i present
    have paid := E₀.registered_fine_room R order p scalar step atoms par band prim F grid J N enough w i
      t mass center mixed eps narrow fit.le (fun a m => pos (a,m)) (fun a m => scale (a,m)) tests u v
    exact paid.increase (mul_le_mul_of_nonneg_right (add_le_add bulk (angular _ err)) np)
  · have empty : IsEmpty (Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
      ⟨fun l => present ⟨(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩⟩
    letI := empty
    have zero := ForcingJet.const (N:=J) (ell:=w) (U:=O) (Z:=O) (0:ℝ)
    rw [norm_zero] at zero
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using zero.increase (mul_nonneg fnn np)

#print axioms ReachedGaussianPartition.registered_fine_room
#print axioms ReachedGaussianPartition.registered_fine_grid_source


/-- A price supplied separately for each ordered pair of original basis
vectors does not require a bound uniform in arbitrary directions. -/
def registeredRoomAssemblyPrice (n : ℕ) : ℝ := ‖observerNodeAssembler (n:=n)‖

theorem registered_room_basis_matrix {I : Type*} [Fintype I]
    (fields : I → X → ChartForm X) (coeff : I → ℝ)
    (O : Set X) (op : IsOpen O) (J : ℕ) (w : Pos) (fee : ℝ) (nn : 0 ≤ fee)
    (jet : ∀ p q : Fin n, ForcingJet J w O O
      (fun y => ∑ l, coeff l * fields l y (nativeSlotBasis n p) (nativeSlotBasis n q)) fee) :
    ForcingJet J w O O (fun y => ∑ l, coeff l • fields l y)
      (registeredRoomAssemblyPrice n * fee) := by
  classical
  let b := nativeSlotBasis n
  let f := fun (a : Fin n × Fin n) (y : X) => ∑ l, coeff l * fields l y (b a.1) (b a.2)
  have per (a : Fin n × Fin n) : ForcingJet J w O O (f a) fee := jet a.1 a.2
  have regular (a) : ContDiffOn ℝ ∞ (f a) O := (per a).smooth
  have family := weighted_jet_finite_family f op regular Subset.rfl w J fee nn
    (fun a => (per a).budget.2)
  let slot := fun y a => f a y
  have raw : ForcingJet J w O O slot fee :=
    ⟨contDiffOn_pi.mpr regular,(contDiffOn_pi.mpr regular).of_le (by simp),family⟩
  refine ForcingJet.congr op Subset.rfl (ForcingJet.linear op Subset.rfl observerNodeAssembler raw) ?_
  intro y _
  apply signedChartSlots
  intro p q
  change _ = observerNodeSlot (slot y) (b p) (b q)
  rw [observerNodeSlot_read]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  <;> rfl

theorem ReachedGaussianPartition.registered_room_basis_grid (step d : Pos) (β : ℝ)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (t : E₀.registeredSheetIndex R step → ℝ)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d β x j})
    (w v : Pos) (bumps : E₀.PhysicalBumps R w) (one : (v:ℝ) ≤ 1) (J : ℕ)
    (fee : ℝ) (nn : 0 ≤ fee)
    (paid : ∀ i : ↥E₀.labels, ∀ p q : Fin n,
      let O := (E₀.equation R i).domain
      ForcingJet J v O O (fun y => ∑ l, t ⟨i,l⟩ *
        chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val y (nativeSlotBasis n p) (nativeSlotBasis n q))
        fee) (observer : ↥E₀.labels) :
    WeightedJetBound J v (E₀.equation R observer).domain
      (fun x => ∑ j, t j • (seed j).chartRead observer x)
      (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
        (materialTensorPullbackPrice J (registeredNodeTransition site J)*(registeredRoomAssemblyPrice n*fee)))) := by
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
      (registeredRoomAssemblyPrice n*fee) := by
    let N := E₀.equation R i
    let field := fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) =>
      chartTensorField (site.chart (owner i.val)) (seed ⟨i,l⟩).tensorField.val
    have h := registered_room_basis_matrix field (fun l => t ⟨i,l⟩) N.domain N.openDomain J v fee nn (paid i)
    have eq : chartTensorField (site.chart (owner i.val)) (room i).tensorField.val =
        fun z => ∑ l, t ⟨i,l⟩ • field l z := by
      funext z
      simp only [room,ReachedGaussianPartition.registeredAggregateTarget,gaugeTensorSumChart,
        Fin.sum_univ_one,one_smul,field]
    rw [eq]
    exact h.budget.2
  simp only [Fintype.sum_sigma]
  exact E₀.registered_history_initial R room gone w v bumps one J _
    (mul_nonneg (show 0 ≤ registeredRoomAssemblyPrice n from norm_nonneg _) nn) mat observer

set_option maxHeartbeats 18000000 in
/-- Charge the sum of all angular errors only once. The input is a
per-label continuum estimate and an angular discrepancy at each original
site. An empty product of labels and sites requires neither estimate. -/
theorem ReachedGaussianPartition.registered_fine_grid_slots
    (order p : ℕ) (scalar : ℝ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (F : ℕ → ℝ) (grid : E₀.RegisteredMaskedGrid R order p scalar step atoms par band prim F)
    (fine : x = blockExponent stage + 2*par.β)
    (J N : ℕ) (enough : J ≤ N) (w : Pos) (hw : (w:ℝ) = Real.sqrt (site.amplitude^blockExponent stage))
    {b : Pos} (bumps : E₀.PhysicalBumps R b) (t : E₀.registeredSheetIndex R step → ℝ)
    (base loss target : ℝ) (nb : 0 ≤ base)
    (degree : ℕ) (high : (registered_fine_room_degree par J loss target).choose ≤ degree)
    (B radius : ℝ) (nn : 0 ≤ B) (nr : 0 ≤ radius) :
      let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let cap := ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose
      let C := (registered_fine_angular_price n J N enough).choose
      let seed := fun j : E₀.registeredSheetIndex R step =>
        E₀.registeredNormalizedColumn R d (atoms j.1 j.2)
          (E₀.chargedGridPrimary R order p scalar par band j.1 d step j.2) (prim j.1 j.2)
      let fee := base + site.amplitude^target
      (step:ℝ) = (d:ℝ) * site.amplitude^par.β → site.amplitude ≤ (cap:ℝ) →
      (∀ i : ↥E₀.labels, Nonempty (E₀.chargedGridIndex R i step) →
        let idx := Fintype.equivFin (E₀.chargedGridIndex R i step)
        let c := fun j : E₀.chargedGridIndex R i step => physicalLatticeSite (step:ℝ) j.2.val
        let strength := fun j : E₀.chargedGridIndex R i step =>
          E₀.actualStrength R order p scalar i j.1 d (c j)
        ∃ (mass : Fin (R i.val).packet.count → X → ℝ)
          (center mixed : Fin (R i.val).packet.count → ℝ) (eps : E₀.chargedGridIndex R i step → ℝ),
          (∀ j, 0 < strength j) ∧ (∀ j, t ⟨i,idx j⟩ * strength j = mass j.1 (c j)) ∧
          (∀ p₀ p₁ : Fin n, E₀.RegisteredFineRoomSlotTests R order step d w (site.amplitude^par.β)
            atoms J N i mass center mixed eps (nativeSlotBasis n p₀) (nativeSlotBasis n p₁)) ∧
          (∑ a, (center a + C * mixed a)) ≤ base ∧
          (∑ j, eps j) ≤ B * site.amplitude^(-loss) * (radius * site.amplitude^par.β)^(degree+1)) →
      ∀ observer : ↥E₀.labels,
        WeightedJetBound J w (E₀.equation R observer).domain
          (fun y => ∑ j, t j • (seed j).chartRead observer y)
          (‖integerFeedbackStressRead tensor‖*((physicalMaterialOverlap (n:=n) M L:ℝ)*
            (materialTensorPullbackPrice J (registeredNodeTransition site J)*(registeredRoomAssemblyPrice n*fee)))) := by
  classical
  intro d cap C seed fee hs entered rooms observer
  have hd : (d:ℝ) = Real.sqrt (site.amplitude^(blockExponent stage + 2*par.β)) := by
    change Real.sqrt (site.amplitude^x) = _
    rw [fine]
  obtain ⟨narrow,fit,angular⟩ :=
    ((registered_fine_room_degree par J loss target).choose_spec degree high B radius nn nr).choose_spec
      site.amplitude site.positive site.small entered w d step hw hd hs
  have one : (w:ℝ) ≤ 1 := by
    rw [hw]
    exact (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small
      (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  have fnn : 0 ≤ fee := add_nonneg nb (Real.rpow_pos_of_pos site.positive _).le
  refine E₀.registered_room_basis_grid R step d par.β seed t
    (fun j => E₀.registered_room_masked_off R order p scalar step atoms par band prim F grid j)
    b w bumps one J fee fnn ?_ observer
  intro i p₀ p₁ O
  by_cases present : Nonempty (E₀.chargedGridIndex R i step)
  · obtain ⟨mass,center,mixed,eps,pos,scale,tests,bulk,err⟩ := rooms i present
    have paid := E₀.registered_fine_room_slot R order p scalar step atoms par band prim F grid J N enough w i
      t mass center mixed eps narrow fit.le (fun a m => pos (a,m)) (fun a m => scale (a,m))
      (nativeSlotBasis n p₀) (nativeSlotBasis n p₁) (tests p₀ p₁)
    exact paid.increase (add_le_add bulk (angular _ err))
  · have empty : IsEmpty (Fin (Fintype.card (E₀.chargedGridIndex R i step))) :=
      ⟨fun l => present ⟨(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩⟩
    letI := empty
    have zero := ForcingJet.const (N:=J) (ell:=w) (U:=O) (Z:=O) (0:ℝ)
    rw [norm_zero] at zero
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using zero.increase fnn

#print axioms ReachedGaussianPartition.registered_fine_grid_slots

end RegisteredFineRoom

variable (H₁ : ReachedGaussianTarget R E₀)

/-- The price for the signed density on the old, wider integration
domain, obtained from the actual normalized history. -/
theorem ReachedGaussianTarget.registered_signed_density_reprice
    (order m N q : ℕ) (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (d w : Pos) (inside : (d:ℝ) ≤ w) («D» : ℝ) :
    let O := (E₀.equation R i).domain
    let K := closedBall (R i.val).center (E₀.width i.val)
    let f := (H₁.registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
    WeightedJetBound (N+(q+5)) d O (fun z => (d:ℝ)^m • f z) «D» →
    WeightedJetBound (N+(q+5)) w K f (((w:ℝ)/(d:ℝ))^(N+(q+5)) * («D»/(d:ℝ)^m)) := by
  intro O K f price
  have raw := unscale_material_source (E₀.equation R i).openDomain f
    (((H₁.registeredSignedStage R E₀ order m).densityRead_spec R E₀ order 1 0 i a).1.contDiffOn)
    d m «D» price
  have sub : K ⊆ O := (E₀.buffer i.val).2.trans inter_subset_left
  have small : WeightedJetBound (N+(q+5)) d K f («D»/(d:ℝ)^m) :=
    ⟨raw.1,fun l hl z hz => raw.2 l hl z (sub hz)⟩
  exact weighted_jet_scale_comparison f K d w _ small ((one_le_div d.property).mpr inside)
    (by rw [div_mul_cancel₀ _ d.property.ne'])

#print axioms ReachedGaussianTarget.registered_signed_density_reprice
#print axioms registered_same_band_price_loss
#print axioms registered_narrow_return_depth

end ObserverNodePrices

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
