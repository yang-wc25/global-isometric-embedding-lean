import CriticalEmbedding.Feedback.GaugeDiagonal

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

section GaugeMeanPlacement

open GlobalEmbedding.Paper.SymmetricSquareNorms

theorem gaugeTensorSumChart {I : Type*} [Fintype I] (c:ℝ)
    (fields:I→SymmetricTensorSection (I:=IM) (M:=M)) (ob:OpenPartialHomeomorph M X) (y:X) :
    chartTensorField ob (materialTensorSum c fields).val y = c • ∑ i,chartTensorField ob (fields i).val y := by
  classical
  ext u v
  change (c • ∑ i,(fields i).val (ob.symm y)) (inverseChartTangent ob y u) (inverseChartTangent ob y v) = _
  simp only [LinearMap.smul_apply, LinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,smul_eq_mul]
  all_goals rfl


def registeredGaugeDelta (F G : SymmetricTensorSection (I:=IM) (M:=M)) :
    SymmetricTensorSection (I:=IM) (M:=M) := by
  refine ⟨F.val - G.val, ?_⟩
  intro x
  constructor
  intro u v
  change F.val x u v - G.val x u v = F.val x v u - G.val x v u
  rw [(F.property x).eq u v, (G.property x).eq u v]

private theorem gaugeStressSlot (T : SymmetricTensorSection (I:=IM) (M:=M))
    (ob : OpenPartialHomeomorph M X) (j : S ≃ₗ[ℝ] SymmetricSquare X) (y u v : X) :
    integerFeedbackStressRead j (chartTensorField ob T.val y)
      (j.symm (symmetricSquareProduct X u v)) = chartTensorField ob T.val y u v := by
  have symm : chartTensorField ob T.val y u v = chartTensorField ob T.val y v u :=
    (T.property (ob.symm y)).eq (inverseChartTangent ob y u) (inverseChartTangent ob y v)
  rw [integerFeedbackStressRead_product, symm]
  ring

/-- The original angular masses act on both global positions prior to differentiation. -/
def ReachedGaussianPartition.registeredGridTensor (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) :
    SymmetricTensorSection (I:=IM) (M:=M) :=
  materialTensorSum 1 (fun i : ↥E₀.labels =>
    materialTensorSum 1 (fun l : Fin (Fintype.card (E₀.chargedGridIndex R i step)) =>
      let G := (atoms i l).positions (prim i l)
      materialTensorSum 1 (fun a : Fin (atoms i l).count =>
        physicalHermitianMeanTensor (G.realPosition a) (G.imagPosition a))))

theorem ReachedGaussianPartition.registered_grid_tensor_chart (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (ob : OpenPartialHomeomorph M X) :
    chartTensorField ob (E₀.registeredGridTensor R order step atoms prim).val =
      fun y => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob y := by
  funext y
  simp only [ReachedGaussianPartition.registeredGridTensor, gaugeTensorSumChart, one_smul,
    OriginalAngularAtoms.diagonal, GlobalSamplingPrimary.chartMean]

private theorem gaugeJetCongr {f g : X → ℝ} {k : ℕ} {δ B : ℝ} {z : X}
    {O : Set X} (opened : IsOpen O) (inside : z ∈ O) (same : EqOn f g O)
    (old : Nonempty (QuarticComponentJet g z k δ B)) :
    Nonempty (QuarticComponentJet f z k δ B) := by
  obtain ⟨J⟩ := old
  let V := J.window ∩ O
  have vo : IsOpen V := J.isOpen.inter opened
  have here : z ∈ V := ⟨J.mem,inside⟩
  have eq : EqOn f g V := fun _ hy => same hy.2
  refine ⟨⟨V,vo,here,?_,?_⟩⟩
  · exact (J.reg.mono (show V ⊆ J.window from inter_subset_left)).congr_of_mem (fun _ hy => eq hy) here
  · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here]
    exact J.restrict_bound vo here

set_option maxHeartbeats 12000000 in
/-- Exact signed placement of the full change of sampled diagonals. The
original component jet is transported on its own window. The remaining
material liability is the explicit signed leading field below. -/
theorem ReachedGaussianPartition.registered_gauge_placed_mean (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β) :
    let d := Real.sqrt (site.amplitude^x)
    let frozen := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let T₀ := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let N := E₀.equation R
    let A := E₀.cover R
    let table := E₀.table R order
    let selected := fun i:↥E₀.labels => fitMeanField (A i) 1 0
      (fun z:(N i).domain => (N i).readGlobalMeanTensor T₀ z.val)
    let leading := fun (i:↥E₀.labels) (z:X) =>
      if hz:z∈(N i).domain then (table i).operator 0 (selected i) ⟨z,hz⟩ else 0
    ∃ P:↥E₀.labels→QuarticMeanField n M,(∀ i,tsupport (P i).field⊆tsupport (E₀.amplitude R i)) ∧
      E₀.PlacedMaterialGerms R order 1 0 T₀ P ∧
      ∀ (j:S≃ₗ[ℝ] SymmetricSquare X) (obs:OpenPartialHomeomorph M X),
        obs∈IsManifold.maximalAtlas IM ∞ M →
        let back := fun i:↥E₀.labels => (site.chart (owner i.val):M→X) ∘ (obs.symm:X→M)
        let strain := fun y =>
          integerFeedbackStressRead j (chartTensorField obs (linearStrain (I:=IM) site.σ
            site.reference (finiteNormalMean Finset.univ P).field) y)
        let right := fun y => ∑ i,(E₀.amplitude R i (obs.symm y))^2 •
          ((leading i (back i y)).comp (meanObserverStressMap j (N i).stress (fderiv ℝ (back i) y)))
        let priorGrid := fun y => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) obs y
        let nextGrid := fun y => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) obs y
        ∀ (continuum : X → ChartForm X) (z : X), z ∈ obs.target →
        ∀ (u v : X) (k : ℕ) (eps : ℝ),
          let slot := j.symm (symmetricSquareProduct X u v)
          let fee := (2*eps*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)
          Nonempty (QuarticComponentJet (fun y => (continuum y-priorGrid y) u v) z k site.δ fee) →
          Nonempty (QuarticComponentJet (fun y =>
            (continuum y-nextGrid y) u v - strain y slot - right y slot) z k site.δ fee) := by
  classical
  intro d frozen T₀ N A table selected leading
  have delta (obs : OpenPartialHomeomorph M X) :
      chartTensorField obs T₀.val =
        (fun y => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (frozen i l) obs y) -
        (fun y => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) obs y) := by
    change chartTensorField obs ((E₀.registeredGridTensor R order step atoms frozen).val -
      (E₀.registeredGridTensor R order step atoms prim).val) = _
    rw [chartTensorField_sub, E₀.registered_grid_tensor_chart R order step atoms frozen obs,
      E₀.registered_grid_tensor_chart R order step atoms prim obs]
  have reg (i : ↥E₀.labels) : ContDiffOn ℝ ∞ (chartTensorField (site.chart (owner i.val)) T₀.val)
      (N i).domain := by
    let e := site.chart (owner i.val)
    have maxe : e ∈ IsManifold.maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
        (site.center (owner i.val)) site.scale
    rw [delta]
    apply ContDiffOn.mono _ (N i).inside
    exact (ContDiffOn.sum (s:=Finset.univ) (fun a _ => ContDiffOn.sum (s:=Finset.univ)
      (fun l _ => (atoms a l).diagonal_smooth (frozen a l) e maxe))).sub
      (ContDiffOn.sum (s:=Finset.univ) (fun a _ => ContDiffOn.sum (s:=Finset.univ)
        (fun l _ => (atoms a l).diagonal_smooth (prim a l) e maxe)))
  obtain ⟨P, support, germs, reads⟩ := E₀.place_common_tensor_with_germs R order 1 0 T₀ reg
  refine ⟨P,support,germs,?_⟩
  intro j obs maximal back strain right priorGrid nextGrid continuum z hz u v k eps slot fee old
  refine gaugeJetCongr obs.open_target hz ?_ old
  intro y hy
  have read : integerFeedbackStressRead j (chartTensorField obs T₀.val y) - strain y = right y :=
    (reads j obs maximal).1 hy
  have slotEq : integerFeedbackStressRead j (chartTensorField obs T₀.val y)
      (j.symm (symmetricSquareProduct X u v)) - strain y slot = right y slot :=
    congrArg (fun f : StrongDual ℝ S => f slot) read
  rw [gaugeStressSlot] at slotEq
  have atY : chartTensorField obs T₀.val y = priorGrid y - nextGrid y := congrFun (delta obs) y
  rw [atY] at slotEq
  simp only [ContinuousLinearMap.sub_apply] at slotEq ⊢
  linarith only [slotEq]

#print axioms ReachedGaussianPartition.registered_gauge_placed_mean

section GaugeReserve

open GlobalEmbedding.Paper.SymmetricSquareNorms

/-- The coefficient of d² for one angular node. When applied to positions,
the angular mass is already present in both fields. -/
def registeredGaugeSlotLoad {Θ : Type*} (F G : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (ob : OpenPartialHomeomorph M X) (z : X) (d : Pos) : ℝ :=
  ‖F.chartMean ob θ z - G.chartMean ob θ z‖ / (d:ℝ)^2

theorem registered_slot_off {site : Site} (T : FixedGaussianMaterial site)
    {Θ : Type*} (F : GlobalSamplingPrimary Θ n M) (θ : Θ) (amp : ℝ)
    (re : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (im : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) (off : ob.symm z ∉ T.chart.symm '' T.body) :
    F.chartMean ob θ z = 0 := by
  let G := F.select (fun _ : Unit => θ)
  have supp : ∀ j, tsupport (G.realPosition j) ⊆ T.chart.symm '' T.body ∧
      tsupport (G.imagPosition j) ⊆ T.chart.symm '' T.body := by
    intro j
    change tsupport (F.realPosition θ) ⊆ _ ∧ tsupport (F.imagPosition θ) ⊆ _
    rw [re,im]
    exact ⟨(tsupport_smul_subset_right (fun _ : M => amp) _).trans T.real_spec.2.1,
      (tsupport_smul_subset_right (fun _ : M => amp) _).trans T.imag_spec.2.1⟩
  exact (G.chartMean_eventually_zero_off ob maximal _ T.closedBody supp hz off).self_of_nhds ()

set_option maxHeartbeats 3500000 in
theorem registered_slot_pull {site : Site} (T : FixedGaussianMaterial site)
    {Θ : Type*} (F : GlobalSamplingPrimary Θ n M) (θ : Θ) (amp : ℝ)
    (re : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (im : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) (live : ob.symm z ∈ T.chart.source) :
    let t := (T.chart : M → X) ∘ ob.symm
    ∀ u v : X, F.chartMean ob θ z u v =
      amp^2 * registeredNativeGram T (t z) (fderiv ℝ t z u) (fderiv ℝ t z v) := by
  intro t u v
  let e := T.chart
  let x := t z
  have hx : x ∈ e.target := e.map_source live
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart T.source) (site.center T.source) site.scale
  have pull : F.chartMean ob θ z =
      (F.chartMean e θ x).bilinearComp (fderiv ℝ t z) (fderiv ℝ t z) := by
    unfold GlobalSamplingPrimary.chartMean
    rw [chartTensorField_eq_maximalCoordinates,chartTensorField_eq_maximalCoordinates]
    exact maximalTensorCoordinates_transition atlas maximal _ hz live
  have dr : fderiv ℝ (F.realPosition θ ∘ (e.symm : X → M)) x = amp • fderiv ℝ T.nativeReal x := by
    have germ : F.realPosition θ ∘ (e.symm : X → M) =ᶠ[𝓝 x] fun y => amp • T.nativeReal y := by
      rw [re]
      filter_upwards [T.real_spec.2.2 x hx] with y hy
      exact congrArg (fun b : Y => amp • b) hy
    exact (germ.fderiv_eq (𝕜 := ℝ)).trans
      (((T.native_regular.1.differentiable (by simp) x).hasFDerivAt.const_smul amp).fderiv)
  have di : fderiv ℝ (F.imagPosition θ ∘ (e.symm : X → M)) x = amp • fderiv ℝ T.nativeImag x := by
    have germ : F.imagPosition θ ∘ (e.symm : X → M) =ᶠ[𝓝 x] fun y => amp • T.nativeImag y := by
      rw [im]
      filter_upwards [T.imag_spec.2.2 x hx] with y hy
      exact congrArg (fun b : Y => amp • b) hy
    exact (germ.fderiv_eq (𝕜 := ℝ)).trans
      (((T.native_regular.2.differentiable (by simp) x).hasFDerivAt.const_smul amp).fderiv)
  have readR (w : X) : weightChartVelocity e (F.realPosition θ) x w = amp • fderiv ℝ T.nativeReal x w :=
    (fderiv_chart_repr_apply _ e atlas hx
      ((F.realSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : X →L[ℝ] Y => l w) dr)
  have readI (w : X) : weightChartVelocity e (F.imagPosition θ) x w = amp • fderiv ℝ T.nativeImag x w :=
    (fderiv_chart_repr_apply _ e atlas hx
      ((F.imagSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : X →L[ℝ] Y => l w) di)
  rw [pull]
  let A := fderiv ℝ t z
  change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (F.realPosition θ) x (A u))
    (weightChartVelocity e (F.realPosition θ) x (A v)) +
    inner ℝ (weightChartVelocity e (F.imagPosition θ) x (A u))
      (weightChartVelocity e (F.imagPosition θ) x (A v))) =
    amp^2 * registeredNativeGram T x (A u) (A v)
  simp only [readR,readI,real_inner_smul_left,real_inner_smul_right,registeredNativeGram]
  ring

set_option maxHeartbeats 5000000 in
/-- Evaluate the zeroth jet from registered_gauge_atom_gram on an arbitrary
observer. Both slots use the same transition derivative. The complement of
the original compact cutoff body costs exactly zero. -/
theorem registered_gauge_slot_load {site : Site} (T U : FixedGaussianMaterial site)
    (src : U.source = T.source) (body : U.body = T.body)
    {Θ : Type*} (F G : GlobalSamplingPrimary Θ n M) (θ : Θ) (amp : ℝ)
    (fr : F.realPosition θ = amp • T.onManifold T.nativeReal)
    (fi : F.imagPosition θ = amp • T.onManifold T.nativeImag)
    (gr : G.realPosition θ = amp • U.onManifold U.nativeReal)
    (gi : G.imagPosition θ = amp • U.onManifold U.nativeImag)
    (c : X) (d : Pos) (ξ : StrongDual ℝ X) (C «D» : Y) (L K : X →L[ℝ] Y) (ρ A : ℝ)
    (jet : ∀ u v : X,
      let read := fun (B : FixedGaussianMaterial site) (w : X) =>
        registeredNativeGram (site:=site) B (c+(d:ℝ) • w) u v
      ForcingJet 0 ⟨1,one_pos⟩ univ (GaussianPrimary.offset c d '' T.body)
        (read U - read T) (registeredGaugeGramPrice 0 d ξ C «D» L K ρ A u v))
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ ob.target) :
    let t := (T.chart : M → X) ∘ ob.symm
    let B := (2:ℝ)^(0+1:ℕ)*A*(‖(d:ℝ) • «D»‖ + ‖L‖*ρ) +
      (2:ℝ)^(0+1:ℕ)*A*(‖(-(d:ℝ)) • C‖ + ‖K‖*ρ)
    registeredGaugeSlotLoad F G θ ob z d ≤
      if ob.symm z ∈ T.chart.symm '' T.body then
        (amp * ((|(d:ℝ)| + ‖ξ‖) * |B| * ‖fderiv ℝ t z‖))^2 else 0 := by
  classical
  intro t B
  have chart : U.chart = T.chart := congrArg site.chart src
  by_cases live : ob.symm z ∈ T.chart.symm '' T.body
  · rw [if_pos live]
    have active : ob.symm z ∈ T.chart.source := by
      obtain ⟨y,hy,eq⟩ := live
      exact eq ▸ T.chart.map_target (T.target hy)
    have mem : t z ∈ T.body := by
      obtain ⟨y,hy,eq⟩ := live
      change T.chart (ob.symm z) ∈ _
      rw [← eq,T.chart.right_inv (T.target hy)]
      exact hy
    have old := registered_slot_pull T F θ amp fr fi ob maximal z hz active
    have fresh := registered_slot_pull U G θ amp gr gi ob maximal z hz (by rw [chart]; exact active)
    rw [chart] at fresh
    let J := fderiv ℝ t z
    let r := (|(d:ℝ)| + ‖ξ‖) * |B| * ‖J‖
    let b := fun w : X => |(d:ℝ)| * (‖w‖*B) + |ξ w| * B
    have bound (u : X) : |b (J u)| ≤ r*‖u‖ := by
      have op : |ξ (J u)| ≤ ‖ξ‖*‖J u‖ := by simpa only [Real.norm_eq_abs] using ξ.le_opNorm (J u)
      have eq : b (J u) = (|(d:ℝ)| * ‖J u‖ + |ξ (J u)|)*B := by dsimp [b]; ring
      rw [eq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |(d:ℝ)| * ‖J u‖+|ξ (J u)|)]
      calc
        _ ≤ (|(d:ℝ)| * ‖J u‖ + ‖ξ‖*‖J u‖)*|B| :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl op) (abs_nonneg _)
        _ = ((|(d:ℝ)| + ‖ξ‖)*|B|)*‖J u‖ := by ring
        _ ≤ ((|(d:ℝ)| + ‖ξ‖)*|B|)*(‖J‖*‖u‖) :=
          mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)
        _ = _ := by dsimp [r]; ring
    unfold registeredGaugeSlotLoad
    apply (div_le_iff₀ (pow_pos d.property 2)).mpr
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have row := (jet (J u) (J v)).budget.2.2 0 le_rfl (GaussianPrimary.offset c d (t z)) ⟨_,mem,rfl⟩
    have back : c+(d:ℝ) • GaussianPrimary.offset c d (t z) = t z := by
      dsimp only [GaussianPrimary.offset]
      rw [smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
      abel
    have diff : |registeredNativeGram U (t z) (J u) (J v) -
        registeredNativeGram T (t z) (J u) (J v)| ≤ (d:ℝ)^2 * (b (J u)*b (J v)) := by
      simpa only [Pi.sub_apply,back,pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,
        registeredGaugeGramPrice,b,B] using row
    change ‖F.chartMean ob θ z u v - G.chartMean ob θ z u v‖ ≤ _
    rw [Real.norm_eq_abs,abs_sub_comm,fresh,old,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg amp)]
    have product : b (J u)*b (J v) ≤ (r*‖u‖)*(r*‖v‖) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (bound u) (bound v) (abs_nonneg _) ((abs_nonneg _).trans (bound u))
    exact (mul_le_mul_of_nonneg_left (diff.trans
      (mul_le_mul_of_nonneg_left product (sq_nonneg _))) (sq_nonneg amp)).trans
        (le_of_eq (by dsimp only [r,J]; ring))
  · have off : ob.symm z ∉ U.chart.symm '' U.body := by rw [chart,body]; exact live
    rw [if_neg live,registeredGaugeSlotLoad,registered_slot_off T F θ amp fr fi ob maximal z hz live,
      registered_slot_off U G θ amp gr gi ob maximal z hz off,sub_zero,norm_zero,zero_div] <;> exact le_rfl

/-- Both frequency bands leave a common exponent after the density reserve.
Only the constraints on the actual feedback parameters are used. -/
theorem registered_reserve_exponent {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β) :
    par.β + par.η + (1023/1024:ℝ)*blockExponent stage ≤ x := by
  have det := par.determinant_loss
  unfold physicalFeedbackMargin at det
  have nn : 0 ≤ 2*(n:ℝ)*par.β := mul_nonneg (by positivity) par.beta_pos.le
  rcases band with eq | eq <;> rw [eq] <;>
    linarith only [det,nn,par.fine_width,par.beta_pos,blockExponent_pos stage]

/-- A fixed coefficient may also be bought before choosing the amplitude.
This leaves a loss of 511/512 of the block exponent for all live nodes. -/
theorem registered_reserve_entry (stage : ℕ) (C : ℝ) (nn : 0 ≤ C) :
    let b := blockExponent stage
    let cap := fixedSourceThreshold C (b/1024) 128
    0 < cap ∧ ∀ a : ℝ, 0 < a → a ≤ cap →
      C * a^(-((511/512:ℝ)*b)) ≤ 128 * a^(-((1023/1024:ℝ)*b)) := by
  intro b cap
  have pos : 0 < b := blockExponent_pos stage
  have entry := fixedSourceThreshold_spec nn (show 0 < b/1024 by positivity)
    (by norm_num : (0:ℝ) < 128)
  refine ⟨entry.1,?_⟩
  intro a ha under
  have paid : a^(b/1024)*C ≤ 128 := by
    simpa only [one_mul,pow_one] using entry.2.2 a 1 ha under one_pos le_rfl 1 le_rfl C nn le_rfl
  calc
    _ = (a^(b/1024)*C)*a^(-((1023/1024:ℝ)*b)) := by
      rw [show -((511/512:ℝ)*b)=b/1024 + -((1023/1024:ℝ)*b) by ring,Real.rpow_add ha]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg ha.le _)

theorem registered_reserve_paid {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    {a : ℝ} (hp : 0 < a) (one : a ≤ 1) (d : Pos) (width : (d:ℝ)^2 = a^x)
    {fee : ℝ} (cost : fee ≤ 128*a^(-((1023/1024:ℝ)*blockExponent stage))) :
    fee*(d:ℝ)^2 ≤ 128*a^(par.β+par.η) := by
  rw [width]
  refine (mul_le_mul_of_nonneg_right cost (Real.rpow_nonneg hp.le _)).trans ?_
  rw [mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp one
    (by linarith only [registered_reserve_exponent par band])) (by norm_num)

set_option maxHeartbeats 6000000 in
/-- Charge the actual discrete tensor in one observer. The sum uses the
positions with their original angular weights, with no cardinality bound. -/
theorem ReachedGaussianPartition.registered_gauge_grid_load (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (i : ↥E₀.labels) (z : X) (d : Pos) :
    let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let ob := site.chart (owner i.val)
    let fee := ∑ j : ↥E₀.labels, ∑ l, ∑ a : Fin (atoms j l).count,
      registeredGaugeSlotLoad ((atoms j l).positions (frozen j l))
        ((atoms j l).positions (prim j l)) a ob z d
    ‖(E₀.equation R i).readGlobalMeanTensor T z‖ ≤
      (‖integerFeedbackStressRead tensor‖*fee)*(d:ℝ)^2 := by
  intro T ob fee
  have grid : ‖chartTensorField ob T.val z‖ ≤ fee*(d:ℝ)^2 := by
    change ‖chartTensorField ob ((E₀.registeredGridTensor R order step atoms frozen).val -
      (E₀.registeredGridTensor R order step atoms prim).val) z‖ ≤ _
    rw [chartTensorField_sub,E₀.registered_grid_tensor_chart R order step atoms frozen ob,
      E₀.registered_grid_tensor_chart R order step atoms prim ob,Pi.sub_apply]
    simp only [fee,OriginalAngularAtoms.diagonal,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [registeredGaugeSlotLoad,div_mul_cancel₀ _ (pow_ne_zero 2 d.property.ne')] <;> exact le_rfl
  have stress : (E₀.equation R i).stress = tensor := (R i.val).tensor_eq
  have read : (E₀.equation R i).readGlobalMeanTensor T z =
      integerFeedbackStressRead tensor (chartTensorField ob T.val z) := by
    rw [(E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead]
    change integerFeedbackStressRead (E₀.equation R i).stress (chartTensorField ob T.val z) = _
    rw [stress]
  rw [read,mul_assoc]
  exact ((integerFeedbackStressRead tensor).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left grid (norm_nonneg _))

set_option maxHeartbeats 6000000 in
/-- A zeroth-order receipt on the original signed solve needs neither a
positive-order jet of the difference nor a supremum over an enlarged chart. -/
theorem ReachedGaussianPartition.registered_gauge_grid_reserve (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (p : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (band : x = blockExponent stage ∨ x = blockExponent stage + 2*par.β)
    (i : ↥E₀.labels) (z : (E₀.equation R i).domain)
    {m₀ : ℕ} (slots : Fin m₀ ≃ Fin (R i.val).packet.count) (count : ℕ) (hm : m₀ ≤ count)
    (M₀ γ : ℝ) (positive : 0 < γ)
    (value : ∀ y ∈ (E₀.equation R i).domain, ‖(R i.val).packet.templateRaw slots y‖ ≤ M₀)
    (margin : ∀ y ∈ (E₀.equation R i).domain, ∀ a : Fin m₀, ∀ u : X, ‖u‖=1 →
      let q := (R i.val).packet.templateRaw slots y a
      ∃ k, γ ≤ inner ℝ (q.2.1 (q.1 k)) u) :
    let d : Pos := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let frozen := fun j : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band j d step
    let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let ob := site.chart (owner i.val)
    let fee := ∑ j : ↥E₀.labels, ∑ l, ∑ a : Fin (atoms j l).count,
      registeredGaugeSlotLoad ((atoms j l).positions (frozen j l))
        ((atoms j l).positions (prim j l)) a ob z.val d
    let K := materialSheetPrice (StrongDual ℝ S) n count M₀ γ positive 0
    let total := |K| * (‖integerFeedbackStressRead tensor‖ * fee)
    let F := fitMeanField (E₀.cover R i) 1 0
      (fun y => (E₀.equation R i).readGlobalMeanTensor T y.val)
    let G := E₀.gaussian R order i
    ∀ H₁ : ReachedGaussianTarget R E₀, H₁.tensorField = T →
      ∀ a : Fin (R i.val).packet.count,
        let Δ := F z (G.labels z a).1 (G.labels z a).2
        |Δ| ≤ total*(d:ℝ)^2 ∧
          (total ≤ 128*site.amplitude^(-((1023/1024:ℝ)*blockExponent stage)) →
            |Δ| ≤ 128*site.amplitude^(par.β+par.η)) := by
  intro d frozen T ob fee K total F G H₁ same a Δ
  let N := E₀.equation R i
  let w : Pos := ⟨1,one_pos⟩
  have pt : ({z.val} : Set X) ⊆ N.domain := singleton_subset_iff.mpr z.property
  have raw : WeightedJetBound 0 w {z.val} ((R i.val).packet.templateRaw slots) (max 1 M₀) := by
    refine ⟨zero_le_one.trans (le_max_left _ _),?_⟩
    intro k hk y hy
    simpa only [Nat.eq_zero_of_le_zero hk,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      (value y (pt hy)).trans (le_max_right 1 M₀)
  have val : WeightedJetBound 0 w {z.val} (H₁.chartRead i) ‖H₁.chartRead i z.val‖ := by
    refine ⟨norm_nonneg _,?_⟩
    intro k hk y hy
    have eq : y = z.val := hy
    simp only [eq,Nat.eq_zero_of_le_zero hk,pow_zero,one_mul,norm_iteratedFDeriv_zero,le_rfl]
  have point := H₁.densityRead_paid R E₀ order 1 0 i slots count hm M₀ γ positive
    0 w {z.val} pt (max 1 M₀) _ (le_max_left _ _) value margin raw val a
  have first : |H₁.densityRead R E₀ order 1 0 i a z.val| ≤ K * ‖H₁.chartRead i z.val‖ := by
    simpa only [K,pow_zero,one_mul,mul_one,Nat.factorial_zero,Nat.cast_one,
      norm_iteratedFDeriv_zero,Real.norm_eq_abs,ite_self,norm_zero,max_eq_right (norm_nonneg _)] using
      point.2 0 le_rfl z.val (mem_singleton _)
  have density : H₁.densityRead R E₀ order 1 0 i a z.val = Δ := by
    rw [(H₁.densityRead_spec R E₀ order 1 0 i a).2 z]
    unfold ReachedGaussianTarget.intensities
    rw [same] <;> rfl
  rw [density,H₁.same i z.property,same] at first
  have grid := E₀.registered_gauge_grid_load R order step atoms frozen prim i z.val d
  have cost : |Δ| ≤ total*(d:ℝ)^2 := by
    dsimp only [total]
    rw [mul_assoc |K|]
    exact first.trans (mul_le_mul (le_abs_self _) grid (norm_nonneg _) (abs_nonneg _))
  refine ⟨cost,fun cap => cost.trans ?_⟩
  exact registered_reserve_paid par band site.positive site.small d
    (Real.sq_sqrt (Real.rpow_nonneg site.positive.le x)) cap

#print axioms registered_gauge_slot_load
#print axioms registered_reserve_exponent
#print axioms registered_reserve_entry
#print axioms ReachedGaussianPartition.registered_gauge_grid_load
#print axioms ReachedGaussianPartition.registered_gauge_grid_reserve


/-- The cardinality paid by the original two-radius return count consumes
less than one 1024th of the block exponent. -/
theorem registered_active_reserve_count {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    {a : ℝ} (hp : 0 < a) (one : a ≤ 1) :
    (2*((2:ℝ≥0):ℝ)*a^(-(P.β+P.β))+5)^n ≤
      9^n * a^(-(blockExponent stage/1024)) := by
  have large : 1 ≤ a^(-(P.β+P.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp one
      (show -(P.β+P.β) ≤ (0:ℝ) by linarith only [P.beta_pos])
  have det := P.determinant_loss
  unfold physicalFeedbackMargin at det
  have b := blockExponent_pos stage
  have pos := Real.rpow_pos_of_pos hp (-(P.β+P.β))
  calc
    _ ≤ (9*a^(-(P.β+P.β)))^n := by
      rw [NNReal.coe_ofNat]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [large]) n
    _ = 9^n * a^(-(P.β+P.β)*(n:ℝ)) := by rw [mul_pow,Real.rpow_mul_natCast hp.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp one
      (by linarith only [det,b,P.eta_pos])) (by positivity)

set_option maxHeartbeats 7000000 in
/-- The price test can be made one live atom at a time. Use the same
enumeration as the charged grid, including the singleton lattice factor.
The coefficient K includes the fixed sheet and stress-reader norms. -/
theorem ReachedGaussianPartition.registered_gauge_active_budget
    {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (sheets angles order : ℕ) (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (sheetCap : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos) (spacing : (step:ℝ) = Real.sqrt site.δ*site.amplitude^P.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleCap : ∀ i l, (atoms i l).count ≤ angles)
    (load : ∀ (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin (atoms i l).count → ℝ) (K C : ℝ) (nn : 0 ≤ C) :
    let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms j.1 j.2).count
    let enum := (Fintype.equivFin layout).symm
    let room := fun a => (enum a).1.1
    let pick := fun a => (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a => physicalLatticeSite (step:ℝ) (pick a).2.val
    let num := registeredReturnCount n M L sheets*angles
    let b := blockExponent stage
    let cap := fixedSourceThreshold ((num:ℝ)*9^n*C) (b/1024) 128
    0 < cap ∧ ∀ src : Fin (Fintype.card layout) → FixedGaussianMaterial site,
      (∀ a, (src a).source = owner (room a).val) →
      (∀ a, (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (room a))) →
      (∀ a, ∀ y ∈ (src a).body, ∀ j, |(y-center a) j| ≤ Real.sqrt site.δ*(((3:ℝ≥0):ℝ)/site.amplitude^P.β)) →
      ∀ o z, z ∈ site.obs o → site.amplitude ≤ cap →
      (∀ a, K * load (room a) (enum a).1.2 (enum a).2.2 ≤
        if (site.chart o).symm z ∈ (src a).chart.symm '' (src a).body then
          C * site.amplitude^(-((1021/1024:ℝ)*b)) else 0) →
      K * (∑ i : ↥E₀.labels, ∑ l, ∑ j, load i l j) ≤
        128*site.amplitude^(-((1023/1024:ℝ)*b)) := by
  classical
  intro layout enum room pick center num b cap
  have entry := registered_reserve_entry stage ((num:ℝ)*9^n*C) (by positivity)
  refine ⟨entry.1,?_⟩
  intro src home held tight o z hz under paid
  let active := activeIntegerPacketModes site.chart (fun a => (src a).source)
    (fun a => (src a).body) o z
  let single := C * site.amplitude^(-((1021/1024:ℝ)*b))
  let term := fun j : layout => K * load j.1.1 j.1.2 j.2.2
  have card : (active.card:ℝ) ≤ (num:ℝ)*(9^n*site.amplitude^(-(b/1024))) :=
    (E₀.registered_primary_charged_count R P sheets angles order w bumps sheetCap
      step spacing atoms angleCap src home held tight o z hz).trans
        (mul_le_mul_of_nonneg_left (registered_active_reserve_count P site.positive site.small)
          (Nat.cast_nonneg _))
  have price : (∑ a, term (enum a)) ≤ ∑ _a ∈ active, single := by
    unfold active activeIntegerPacketModes
    rw [Finset.sum_filter]
    exact Finset.sum_le_sum fun a _ => paid a
  have sn : 0 ≤ single := mul_nonneg nn (Real.rpow_nonneg site.positive.le _)
  calc
    _ = ∑ j : layout, term j := by
      simp only [layout,term,Fintype.sum_sigma,Fintype.sum_prod_type,Fin.sum_univ_one,Finset.mul_sum]
    _ = ∑ a, term (enum a) := (enum.sum_comp term).symm
    _ ≤ ∑ _a ∈ active, single := price
    _ = (active.card:ℝ)*single := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (num:ℝ)*(9^n*site.amplitude^(-(b/1024)))*single :=
      mul_le_mul_of_nonneg_right card sn
    _ = ((num:ℝ)*9^n*C)*site.amplitude^(-((511/512:ℝ)*b)) := by
      dsimp only [single]
      rw [show -((511/512:ℝ)*b) = -(b/1024) + -((1021/1024:ℝ)*b) by ring,
        Real.rpow_add site.positive]
      ring
    _ ≤ _ := entry.2 site.amplitude site.positive under

#print axioms ReachedGaussianPartition.registered_gauge_active_budget

end GaugeReserve


#print axioms registered_gauge_scale_shortfall

/-- Necessary raw coefficient decay on both bands together, prior to signed
placement. Indices may repeat across the bands and use different chart
directions and displacements. Positivity is proved for each actual profile. -/
theorem registered_gauge_two_band_necessary {I : Type*} [Fintype I]
    {a : ℝ} (pos : 0 < a) (small : a < 1)
    (x : Fin 2 → ℝ) (narrow : ∀ b, x b ≤ 1/100)
    (band : I → Fin 2) (d : I → Pos) (width : ∀ i, (d i:ℝ)^2 = a^(x (band i)))
    (P Q : I → X → Y) (ξ : I → StrongDual ℝ X) (w u : I → X)
    (weight : I → ℝ) (nn : ∀ i, 0 ≤ weight i) (eps : ℝ) :
    let c := fun i => weight i * registeredGaugeCorrection (P i) (Q i) (ξ i) (d i) (w i) (u i) (u i)
    (∑ i, c i * (d i:ℝ)^2) ≤ eps * a^(9/8:ℝ) →
    (∑ i, c i) ≤ eps * a^(223/200:ℝ) := by
  intro c paid
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos pos (1/100:ℝ))
  rw [Finset.sum_mul, mul_assoc eps, ← Real.rpow_add pos,
    show (223/200:ℝ)+1/100=9/8 by norm_num]
  refine le_trans (Finset.sum_le_sum ?_) paid
  intro i _
  have hc : 0 ≤ c i := mul_nonneg (nn i)
    (registered_gauge_gram_zero (P i) (Q i) (ξ i) (d i) (w i) (u i)).1
  rw [width i]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases (narrow (band i)).eq_or_lt with eq | lt
  · rw [eq]
  · exact (Real.rpow_lt_rpow_of_exponent_gt pos small lt).le

#print axioms registered_gauge_two_band_necessary

end GaugeMeanPlacement

section GaugeGridJets

/-- Restrict a fee to active points of the actual signed difference. -/
private theorem gaugeLiveJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (v : Pos) (Z O : Set X) (f : X → V)
    (cp : IsCompact Z) (op : IsOpen O) (sub : Z ⊆ O) (smooth : ContDiffOn ℝ ∞ f O) :
    ForcingJet m v O Z f (registeredWindowCost m v (Z ∩ tsupport f) f) := by
  have h := (registered_window_jet m v (Z ∩ tsupport f) O f
    (cp.inter_right (isClosed_tsupport _)) op (inter_subset_left.trans sub) smooth).1
  refine ⟨smooth,h.budget.1,h.budget.2.1,?_⟩
  intro k hk z hz
  by_cases live : z ∈ tsupport f
  · exact h.budget.2.2 k hk z ⟨hz,live⟩
  have dead : f =ᶠ[𝓝 z] fun _ => (0:V) := notMem_tsupport_iff_eventuallyEq.mp live
  rw [(dead.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
  exact h.budget.2.1

/-- One angular list is charged against differences at its own nodes,
with the same positive masses. No absolute value is taken on either
uncorrected tensor separately. -/
theorem registered_gauge_angular_jet {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    (Q : OriginalAngularAtoms ν) (F G : GlobalSamplingPrimary Θ n M)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (m : ℕ) (v : Pos) (Z : Set X) (cp : IsCompact Z) (sub : Z ⊆ ob.target) :
    let diff := fun a => F.chartMean ob (Q.point a) - G.chartMean ob (Q.point a)
    ForcingJet m v ob.target Z (Q.diagonal F ob - Q.diagonal G ob)
      (∑ a, Q.weight a * registeredWindowCost m v (Z ∩ tsupport (diff a)) (diff a)) := by
  intro diff
  have h (a : Fin Q.count) := gaugeLiveJet m v Z ob.target (diff a) cp ob.open_target sub
    ((F.chartMean_smooth ob maximal (Q.point a)).sub (G.chartMean_smooth ob maximal (Q.point a)))
  have each (a : Fin Q.count) : ForcingJet m v ob.target Z (Q.weight a • diff a)
      (Q.weight a * registeredWindowCost m v (Z ∩ tsupport (diff a)) (diff a)) := by
    simpa only [abs_of_pos (Q.positive a)] using ForcingJet.scale ob.open_target sub (Q.weight a) (h a)
  refine ForcingJet.congr ob.open_target sub (ForcingJet.sum ob.open_target sub Finset.univ
    (fun a => Q.weight a • diff a)
    (fun a => Q.weight a * registeredWindowCost m v (Z ∩ tsupport (diff a)) (diff a))
    (fun a _ => each a)) ?_
  intro y _
  simp only [Pi.sub_apply, OriginalAngularAtoms.diagonal_eq_read, OriginalAngularAtoms.read,
    Pi.smul_apply, diff, smul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 8000000 in
theorem ReachedGaussianPartition.registered_gauge_grid_jet (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (m : ℕ) (v : Pos) (Z : Set X) (cp : IsCompact Z) (sub : Z ⊆ ob.target) :
    let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let diff := fun i l a => (frozen i l).chartMean ob ((atoms i l).point a) -
      (prim i l).chartMean ob ((atoms i l).point a)
    ForcingJet m v ob.target Z (chartTensorField ob T.val)
      (∑ i : ↥E₀.labels, ∑ l, ∑ a, (atoms i l).weight a *
        registeredWindowCost m v (Z ∩ tsupport (diff i l a)) (diff i l a)) := by
  intro T diff
  let fee := fun i l => ∑ a, (atoms i l).weight a *
    registeredWindowCost m v (Z ∩ tsupport (diff i l a)) (diff i l a)
  let term := fun i l => (atoms i l).diagonal (frozen i l) ob - (atoms i l).diagonal (prim i l) ob
  have each (i : ↥E₀.labels) := ForcingJet.sum ob.open_target sub Finset.univ (term i) (fee i)
    (fun l _ => registered_gauge_angular_jet (atoms i l) (frozen i l) (prim i l) ob maximal m v Z cp sub)
  refine ForcingJet.congr ob.open_target sub (ForcingJet.sum ob.open_target sub Finset.univ
    (fun i y => ∑ l, term i l y) (fun i => ∑ l, fee i l) (fun i _ => each i)) ?_
  intro y _
  change chartTensorField ob ((E₀.registeredGridTensor R order step atoms frozen).val -
    (E₀.registeredGridTensor R order step atoms prim).val) y = _
  rw [chartTensorField_sub, E₀.registered_grid_tensor_chart R order step atoms frozen ob,
    E₀.registered_grid_tensor_chart R order step atoms prim ob]
  simp only [term, Pi.sub_apply, Finset.sum_sub_distrib]


private theorem gaugeSingleFee {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℕ) (v : Pos) (z : X) (f : X → V) :
    registeredWindowCost m v ({z} ∩ tsupport f) f =
      if z ∈ tsupport f then registeredWindowCost m v {z} f else 0 := by
  by_cases live : z ∈ tsupport f
  · rw [if_pos live,inter_eq_left.mpr (singleton_subset_iff.mpr live)]
  have disjoint : ({z} : Set X) ∩ tsupport f = ∅ := by
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    intro y hy
    have eq : y = z := Set.mem_singleton_iff.mp hy.1
    exact (live (eq ▸ hy.2)).elim
  rw [if_neg live,disjoint]
  simp [registeredWindowCost]

set_option maxHeartbeats 10000000 in
/-- A pointwise alternative to summing all suprema over a room. Every
inactive angular node contributes exactly zero, for every derivative. -/
theorem ReachedGaussianPartition.registered_gauge_grid_live (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M)
    (m : ℕ) (v : Pos) (z : X) (hz : z ∈ ob.target) :
    let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let diff := fun i l a => (frozen i l).chartMean ob ((atoms i l).point a) -
      (prim i l).chartMean ob ((atoms i l).point a)
    ∀ k ≤ m, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (chartTensorField ob T.val) z‖ ≤
      ∑ i : ↥E₀.labels, ∑ l, ∑ a, (atoms i l).weight a *
        (if z ∈ tsupport (diff i l a) then registeredWindowCost m v {z} (diff i l a) else 0) := by
  intro T diff k hk
  have h := E₀.registered_gauge_grid_jet R order step atoms frozen prim ob maximal m v
    {z} isCompact_singleton (singleton_subset_iff.mpr hz)
  simpa only [gaugeSingleFee] using h.budget.2.2 k hk z (mem_singleton z)

set_option maxHeartbeats 10000000 in
/-- The same signed tensor is read on all original rooms, including their
full active domains. Each room charges only its own closed set. -/
theorem ReachedGaussianPartition.registered_gauge_read_jet (order : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M) (m : ℕ) (v : Pos) :
    let T := registeredGaugeDelta (E₀.registeredGridTensor R order step atoms frozen)
      (E₀.registeredGridTensor R order step atoms prim)
    let fee := fun i : ↥E₀.labels =>
      let ob := site.chart (owner i.val)
      let Z := closure (E₀.equation R i).domain
      let diff := fun j l a => (frozen j l).chartMean ob ((atoms j l).point a) -
        (prim j l).chartMean ob ((atoms j l).point a)
      ∑ j : ↥E₀.labels, ∑ l, ∑ a, (atoms j l).weight a *
        registeredWindowCost m v (Z ∩ tsupport (diff j l a)) (diff j l a)
    ∃ H₁ : ReachedGaussianTarget R E₀, H₁.tensorField = T ∧
      ∀ i : ↥E₀.labels, let N := E₀.equation R i
      ForcingJet m v N.domain N.domain (H₁.chartRead i)
        (‖integerFeedbackStressRead N.stress‖ * fee i) := by
  intro T fee
  have smooth (ob : OpenPartialHomeomorph M X) (maximal : ob ∈ IsManifold.maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target :=
    (E₀.registered_gauge_grid_jet R order step atoms frozen prim ob maximal m v ∅
      isCompact_empty (empty_subset _)).smooth
  let H₁ := E₀.readTarget R T smooth
  refine ⟨H₁,rfl,?_⟩
  intro i N
  let e := site.chart (owner i.val)
  have valid : closure N.domain ⊆ e.target := by
    intro z hz
    have live : z ∈ tsupport (R i.val).ground.gate :=
      subset_tsupport _ (((R i.val).ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero)
    exact (R i.val).normal.inside ((R i.val).packet.inDomain ((R i.val).ground.gateSupport live))
  have maxe : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner i.val))
      (site.center (owner i.val)) site.scale
  have base := E₀.registered_gauge_grid_jet R order step atoms frozen prim e maxe m v
    (closure N.domain) (R i.val).ground.compactCenter valid
  have raw : ForcingJet m v N.domain N.domain (chartTensorField e T.val) (fee i) :=
    ⟨base.smooth.mono N.inside, (base.smooth.mono N.inside).of_le (by simp), base.budget.2.1,
      fun k hk z hz => base.budget.2.2 k hk z (subset_closure hz)⟩
  refine ForcingJet.congr N.openDomain Subset.rfl
    (ForcingJet.linear N.openDomain Subset.rfl (integerFeedbackStressRead N.stress) raw) ?_
  intro z hz
  rw [H₁.same i hz, N.readGlobalMeanTensor_eq_fixedStressRead] <;> rfl

#print axioms ReachedGaussianPartition.registered_gauge_read_jet

/-- Use the actual buffered operator of this installation at grade zero
on the signed grade-one selected intensities. -/
def ReachedGaussianTarget.registeredGaugeLeading (H₁ : ReachedGaussianTarget R E₀)
    (order : ℕ) (i : ↥E₀.labels) : X → StrongDual ℝ S :=
  (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
    (H₁.intensities R E₀ 1 0 i) 0 (R i.val).ground.compactCenter
    (H₁.coefficient R E₀ order 1 0 i) (H₁.thick R E₀ order 1 0 i)).choose

def ReachedGaussianTarget.registeredGaugeForcePrice (H₁ : ReachedGaussianTarget R E₀)
    (order m : ℕ) (i : ↥E₀.labels) (v : Pos) («D» : ℝ) : ℝ :=
  let Z := closure (E₀.equation R i).domain
  let mask := materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let lead := H₁.registeredGaugeLeading R E₀ order i
  (2:ℝ)^m * registeredWindowCost m v Z mask *
    («D» + registeredWindowCost m v Z lead)

set_option maxHeartbeats 10000000 in
theorem ReachedGaussianTarget.registered_gauge_forcing (H₁ : ReachedGaussianTarget R E₀)
    (order m : ℕ) (i : ↥E₀.labels) (v : Pos) («D» : ℝ) :
    let N := E₀.equation R i
    let e := site.chart (owner i.val)
    let δ₀ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) H₁.tensorField 0 0
    ForcingJet m v N.domain N.domain (H₁.chartRead i) «D» →
    ForcingJet m v N.domain N.domain (fun z => -(E₀.part i (e.symm z) • δ₀ z))
      (H₁.registeredGaugeForcePrice R E₀ order m i v «D») := by
  intro N e δ₀ read
  let A := E₀.cover R i
  let tab := E₀.table R order i
  let H := fun p : N.domain => N.readGlobalMeanTensor H₁.tensorField p.val
  let lead := H₁.registeredGaugeLeading R E₀ order i
  let mask := materialChartPart e (E₀.part i)
  have buffered : ContDiff ℝ ∞ lead ∧ ∀ z : N.domain, lead z.val =
      tab.operator 0 (H₁.intensities R E₀ 1 0 i) z :=
    (buffered_spatial_operator (E₀.gaussian R order i) (E₀.energy R order i)
      (H₁.intensities R E₀ 1 0 i) 0 (R i.val).ground.compactCenter
      (H₁.coefficient R E₀ order 1 0 i) (H₁.thick R E₀ order 1 0 i)).choose_spec
  have pay {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X → V)
      (reg : ContDiff ℝ ∞ f) :
      ForcingJet m v N.domain N.domain f (registeredWindowCost m v (closure N.domain) f) := by
    have bought := (registered_window_jet m v (closure N.domain) univ f
      (R i.val).ground.compactCenter isOpen_univ (subset_univ _) reg.contDiffOn).1
    exact ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),bought.budget.2.1,
      fun k hk z hz => bought.budget.2.2 k hk z (subset_closure hz)⟩
  have middle := ForcingJet.sub N.openDomain Subset.rfl read (pay lead buffered.1)
  refine ForcingJet.congr N.openDomain Subset.rfl
    (ForcingJet.product N.openDomain Subset.rfl (pay mask (E₀.charts i).1) middle) ?_
  intro z hz
  let p : N.domain := ⟨z,hz⟩
  have selected : H₁.intensities R E₀ 1 0 i = fitMeanField A 0 0 H := by
    funext x u j
    change (A x).selected 1 0 _ u j = (A x).selected 0 0 _ u j
    simp [PhysicalMeanCover.selected]
  have difference : δ₀ z = lead z - H₁.chartRead i z := by
    rw [H₁.same i hz, show lead z = tab.operator 0 (H₁.intensities R E₀ 1 0 i) p from buffered.2 p]
    change N.materialMeanDifference A tab H₁.tensorField 0 0 z = _
    rw [NormalMeanChart.materialMeanDifference,dif_pos hz]
    change tab.operator 0 (constructedMeanGrade A H 0 tab.operator 0).2 p -
      (constructedMeanGrade A H 0 tab.operator 0).1 p =
        tab.operator 0 (H₁.intensities R E₀ 1 0 i) p - H p
    have init := constructedMeanGrade_initial A H 0 tab.operator
    rw [init.1,init.2,selected]
  change -(E₀.part i (e.symm z) • δ₀ z) = mask z • (H₁.chartRead i z - lead z)
  have sq : mask z = E₀.part i (e.symm z) := materialChartPart_on_target e _ (N.inside hz)
  rw [sq,difference,← smul_neg,neg_sub] <;> rfl

set_option maxHeartbeats 12000000 in
/-- Price the actual grade-one normal field of the signed placement at
unit gain. The source is charged once, with the original row and frame
bounds and the very same amplitude support. -/
theorem ReachedGaussianTarget.registered_gauge_source (H₁ : ReachedGaussianTarget R E₀)
    (order J : ℕ) (i : ↥E₀.labels) (v : Pos) (t B K : ℝ) (thin : (v:ℝ) ≤ 2*t)
    (rows : PurchasedNormalRowBounds (R i.val).normal metric (J+1) (R i.val).packet.window t B K)
    (P : ↥E₀.labels → QuarticMeanField n M)
    (germs : E₀.PlacedMaterialGerms R order 1 0 H₁.tensorField P)
    (support : tsupport (P i).field ⊆ tsupport (E₀.amplitude R i))
    («D» : ℝ) (read : ForcingJet (J+1) v (E₀.equation R i).domain (E₀.equation R i).domain
      (H₁.chartRead i) «D») :
    let e := site.chart (owner i.val)
    let N := E₀.equation R i
    ∃ Q : NormalMeanChart S h site.G e site.slope, ∃ cost : RealizedNormalMean.SourcePrices Q J v,
      e.symm '' Q.support = tsupport (E₀.amplitude R i) ∧
      e.symm '' Q.support ⊆ site.window (owner i.val) ∧
      tsupport (P i).field ⊆ e.symm '' Q.support ∧
      (∀ z ∈ Q.domain, ∀ b ∈ (Q.row z).ker, Q.forcing z b = 0) ∧
      (∀ z ∈ Q.domain, (P i).field ∘ (e.symm : X → M) =ᶠ[𝓝 z] Q.position) ∧
      cost.positionPrice Q = originalMeanGeometryFee (h:=h) N.stress J B 2 |K| *
        H₁.registeredGaugeForcePrice R E₀ order (J+1) i v «D» := by
  intro e N
  let fee := H₁.registeredGaugeForcePrice R E₀ order (J+1) i v «D»
  have geo := rows.2 v thin (R i.val).active (R i.val).subset
  have inv (z : X) (hz : z ∈ N.domain) : FullMetricRowJetPrice (N.metric z) 0 |K| (N.row z) := by
    have eq : N.metric z = metric := congrFun (R i.val).metric_eq z
    rw [eq]
    obtain ⟨onto,right,bound,jets⟩ := rows.1 z ((R i.val).subset hz)
    exact ⟨onto,right,bound.trans (le_abs_self _),fun k hk =>
      (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
  have force := H₁.registered_gauge_forcing R E₀ order (J+1) i v «D» read
  obtain ⟨Q,cost,body,window,_,kernel,germ,price⟩ :=
    H₁.scaled_room_normal_source R E₀ order 1 J 0 0 1 1 one_pos zero_le_one i v P germs
      support B 2 |K| fee (abs_nonneg _) geo.1 geo.2.2 inv (by simpa only [one_smul] using force)
  refine ⟨Q,cost,body,window,by rw [body]; exact support,kernel,?_,?_⟩
  · intro z hz
    have same := germ z hz
    change ((1:ℝ) • (P i).field) ∘ (e.symm : X → M) =ᶠ[𝓝 z] Q.position at same
    rw [one_smul] at same
    exact same
  · rw [price,div_one,one_mul] <;> rfl

#print axioms ReachedGaussianTarget.registered_gauge_forcing
#print axioms ReachedGaussianTarget.registered_gauge_source

end GaugeGridJets

end UniformCore
end RegisteredCoreCost
end TransitionPrice
end FailedRadialRoom
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
