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

def observerNodeSlot (f:Fin n×Fin n→ℝ) : ChartForm X :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

theorem observerNodeSlot_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    observerNodeSlot f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [observerNodeSlot,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

def observerNodeAssembler : (Fin n×Fin n→ℝ)→L[ℝ]ChartForm X :=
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

end ObserverNodePrices
end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
