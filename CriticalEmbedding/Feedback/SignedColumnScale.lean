import CriticalEmbedding.Feedback.SignedColumnUpdates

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
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "Key" => (ℕ ⊕ ℕ)
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {t : ℝ // 0 < t}
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M

section SignedFourthPlacements
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 4500000 in
/-- Transport the native values paid by registered_signed_native. The
finite overlap applies separately at each retained signed order. -/
theorem ReachedGaussianPartition.registered_fourth_signed_position
    {I : Type*} [Fintype I] (V : I → ↥E₀.labels → QuarticMeanField n M) (b fee : I → ℝ)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (live : ∀ j i, tsupport (V j i).field ⊆ tsupport (E₀.amplitude R i))
    (nn : ∀ j, 0 ≤ fee j)
    (native : ∀ j i, ∀ z ∈ (E₀.equation R i).domain,
      ‖(V j i).field ((site.chart (owner i.val)).symm z)‖ ≤ fee j)
    (x : M) :
    ‖(∑ j, b j • (∑ i, (V j i).field)) x‖ ≤
      (physicalMaterialOverlap (n:=n) M L:ℝ) * ∑ j, |b j| * fee j := by
  classical
  have count : (Finset.univ.filter
      (fun i : ↥E₀.labels => x ∈ tsupport (E₀.amplitude R i))).card ≤
      physicalMaterialOverlap (n:=n) M L := by
    obtain ⟨_,_,_,_,«over»,support,_⟩ := bumps
    have same (i : ↥E₀.labels) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter
      (fun i : ↥E₀.labels => x ∈ tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card ≤ _
    simp_rw [same]
    exact «over» x
  rw [Finset.sum_apply,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Pi.smul_apply,Finset.sum_apply,norm_smul,Real.norm_eq_abs,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : ↥E₀.labels, if x ∈ tsupport (E₀.amplitude R i) then fee j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hit
      · rw [((E₀.amplitude_data R).1 i).2.2.1] at hit
        have loc := E₀.subordinate i hit
        let e := site.chart (owner i.val)
        have room : e x ∈ (E₀.equation R i).domain := ((E₀.buffer i.val).2
          (Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
            (Metric.ball_subset_closedBall loc.2))).1
        have val := native j i (e x) room
        rw [show (site.chart (owner i.val)).symm (e x) = x from e.left_inv loc.1] at val
        exact val
      · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (V j i).field from
          fun h => hit (live j i h)),norm_zero] <;> exact le_rfl
    _ = ((Finset.univ.filter (fun i : ↥E₀.labels =>
        x ∈ tsupport (E₀.amplitude R i))).card:ℝ)*fee j := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (nn j)

#print axioms ReachedGaussianPartition.registered_fourth_signed_position

private theorem fourthSignedDelta (order : ℕ) (T : ReachedGaussianTarget R E₀)
    (broad : ℝ) (i : ↥E₀.labels) :
    let N := E₀.equation R i
    let δ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T.tensorField broad 0
    ContDiffOn ℝ ∞ δ N.domain := by
  intro N δ
  let e := site.chart (owner i.val)
  have reg : ContDiffOn ℝ ∞ (chartTensorField e T.tensorField.val) N.domain := by
    have smooth : ContDiffOn ℝ ∞ ((normalMeanStressReader N.stress) ∘ (T.chartRead i)) N.domain :=
      ((normalMeanStressReader N.stress).contDiff.comp (T.smooth i)).contDiffOn
    apply smooth.congr
    intro z hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change chartBilinCoefficient e T.tensorField.val u v z =
      (T.chartRead i z) (N.stress.symm (symmetricSquareProduct X u v))
    rw [T.same i hz]
    exact (N.readGlobalMeanTensor_slot T.tensorField z u v).symm
  let room := R i.val
  have chosen := room.packet.spatial_table_selected_field (site:=site) (i:=owner i.val)
    room.haar room.compact room.active Metric.isOpen_ball room.subset
    (materialChartPart e (E₀.part i)) (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
    room.signed (E₀.table R order i) T.tensorField broad
  exact (room.packet.selected_table_zero_price N (E₀.cover R i) (E₀.table R order i)
    T.tensorField broad room.subset room.signed reg chosen).2.1


set_option maxHeartbeats 5000000 in
private theorem fourthSignedPlacement (order : ℕ) (T : ReachedGaussianTarget R E₀)
    (broad : ℝ) (i : ↥E₀.labels) (a : ℝ) (V : QuarticMeanField n M)
    (live : tsupport V.field ⊆ tsupport (E₀.amplitude R i)) :
    let e := site.chart (owner i.val)
    let field := a • V.field
    let N := E₀.equation R i
    let δ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i) T.tensorField broad 0
    (∀ z ∈ N.domain, V.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] fun y =>
      N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y)
          (-(E₀.part i (e.symm y) • δ y))))) →
    ∃ «D» : NormalMeanChart S h site.G e site.slope,
      tsupport field ⊆ e.symm '' «D».support ∧
      (∀ z ∈ «D».domain, field ∘ (e.symm : X → M) =ᶠ[𝓝 z] «D».position) ∧
      (∀ z ∈ «D».domain, ∀ b ∈ («D».row z).ker, «D».forcing z b = 0) := by
  intro e field N δ germ
  let cut := materialChartPart e (E₀.part i)
  let force := fun z ↦ -(cut z • δ z)
  have regular : ContDiffOn ℝ ∞ force N.domain :=
    ((E₀.charts i).1.contDiffOn.smul (fourthSignedDelta R E₀ order T broad i)).neg
  let D₀ := registeredOwnerChart R E₀ i
  let «D» : NormalMeanChart S h site.G e site.slope := { D₀ with
    forcing := fun z ↦ a • force z
    forcingSmooth := regular.const_smul a
    vanishes := by
      intro z _ off
      have outside : z ∉ tsupport cut := off
      change a • (-(cut z • δ z)) = 0
      rw [image_eq_zero_of_notMem_tsupport outside,zero_smul,neg_zero,smul_zero] }
  refine ⟨«D»,?_,?_,?_⟩
  · have support : tsupport field ⊆ tsupport V.field := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      apply subset_tsupport
      intro zero
      apply hx
      change a • V.field x = 0
      rw [zero,smul_zero]
    intro x hx
    have mem := live (support hx)
    have part : x ∈ tsupport (E₀.part i : M → ℝ) := by
      rwa [← ((E₀.amplitude_data R).1 i).2.2.1]
    have src : tsupport (E₀.part i : M → ℝ) ⊆ e.source :=
      (E₀.subordinate i).trans inter_subset_left
    have inside : e x ∈ tsupport cut := by
      rw [show tsupport cut = e '' tsupport (E₀.part i : M → ℝ) from
        materialChartPart_tsupport e (E₀.part i) src]
      exact ⟨x,part,rfl⟩
    exact ⟨e x,inside,e.left_inv (src part)⟩
  · intro z hz
    have hN : z ∈ N.domain := hz
    filter_upwards [germ z hN,
      N.openDomain.mem_nhds hN] with y hy inside
    have coefficient : metricRowCoefficient (N.metric y) (N.row y) (a • force y) =
        a • metricRowCoefficient (N.metric y) (N.row y) (force y) := by
      ext b
      simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
    change a • V.field (e.symm y) =
      N.frame y ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).symm
        ((-1/2:ℝ) • metricRowCoefficient (N.metric y) (N.row y) (a • force y)))
    rw [coefficient,smul_comm (-1/2:ℝ) a,map_smul,map_smul]
    have value : force y = -(E₀.part i (e.symm y) • δ y) := by
      dsimp only [force]
      rw [show cut y = E₀.part i (e.symm y) from materialChartPart_on_target e (E₀.part i) (N.inside inside)]
    rw [value]
    exact congrArg (a • ·) hy
  · intro z hz b hb
    have gone : δ z b = 0 := N.materialMeanDifference_kills_kernel (E₀.cover R i)
      (E₀.table R order i) T.tensorField broad 0 z hz b hb
    change a * (-(cut z * δ z b)) = 0
    rw [gone,mul_zero,neg_zero,mul_zero]

set_option maxHeartbeats 12000000 in
/-- The old triangle and the actual signed placements can be read on one
observer window. Coefficients can have either sign. The index can enumerate
individual columns and orders or just the orders of an aggregate target. -/
theorem ReachedGaussianPartition.registered_fourth_signed_readings
    (order p : ℕ) (C d : ℝ) {I : Type*} [Fintype I] (T : I → ReachedGaussianTarget R E₀)
    (V : I → ↥E₀.labels → QuarticMeanField n M) (b : I → ℝ)
    (live : ∀ j i, tsupport (V j i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ j, E₀.PlacedMaterialGerms R order 1 0 (T j).tensorField (V j)) :
    ∃ (cnt : ℕ) (means : Fin cnt → QuarticMeanField n M),
      (finiteNormalMean Finset.univ means).field = (E₀.triangleMean R order p C d).field +
        ∑ j, b j • (∑ i, (V j i).field) ∧
      ∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i) := by
  classical
  let J := (Fin (p+1) ⊕ I) × ↥E₀.labels
  let cnt := Fintype.card J
  let name : Fin cnt ≃ J := (Fintype.equivFin J).symm
  let e := fun a : Fin cnt => site.chart (owner (name a).2.val)
  let F := Sum.elim (E₀.triangleFields R order p C) V
  let weight := Sum.elim (fun j : Fin (p+1) => d^j.val) b
  let field := fun a : J =>
    (⟨weight a.1 • (F a.1 a.2).field, (F a.1 a.2).smooth.const_smul (weight a.1)⟩ :
      QuarticMeanField n M)
  let means := field ∘ name
  have placed (a : Fin cnt) :
      ∃ «D» : NormalMeanChart S h site.G (e a) site.slope,
        tsupport (means a).field ⊆ (e a).symm '' «D».support ∧
        (∀ z ∈ «D».domain, (means a).field ∘ ((e a).symm : X → M) =ᶠ[𝓝 z] «D».position) ∧
        (∀ z ∈ «D».domain, ∀ w ∈ («D».row z).ker, «D».forcing z w = 0) := by
    dsimp only [e,means,Function.comp_apply]
    generalize name a = pair
    obtain ⟨j,i⟩ := pair
    cases j with
    | inl l =>
      exact fourthSignedPlacement R E₀ order (E₀.sharedTargets R order C l.val)
        (if l.val = 0 then C else 0) i (d^l.val) (E₀.triangleFields R order p C l i)
        (E₀.triangleFields_support R order p C l i) (E₀.triangleFields_germs R order p C l i)
    | inr l =>
      exact fourthSignedPlacement R E₀ order (T l) 0 i (b l) (V l i) (live l i) (germs l i)
  choose «D» support positions kills using placed
  refine ⟨cnt,means,?_,?_⟩
  · let f := fun a : J => (field a).field
    change (∑ a, f (name a)) = _
    rw [name.sum_comp]
    change (∑ a : (Fin (p+1) ⊕ I) × ↥E₀.labels, f a) = _
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    change (∑ l : Fin (p+1), ∑ i, d^l.val • (E₀.triangleFields R order p C l i).field) +
      (∑ j, ∑ i, b j • (V j i).field) =
      (∑ l : Fin (p+1), d^l.val • (∑ i, (E₀.triangleFields R order p C l i).field)) +
      (∑ j, b j • (∑ i, (V j i).field))
    simp only [Finset.smul_sum]
  · intro a z hz
    have maximal (o : L) : site.chart o ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
    have smoothG : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
      (show ContDiff ℝ ∞ (fun w : Y => (site.scale:ℝ)⁻¹ • w) from
        contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
    obtain ⟨O,read,op,mem,_,seen⟩ := exists_observer_normal_readings_of_placed
      (smoothG.of_le (by simp)) e (fun l => maximal (owner (name l).2.val))
      (fun _ => h) «D» means support positions kills (site.chart a) (maximal a) z hz
    exact ⟨O,read,op,mem,seen⟩

#print axioms ReachedGaussianPartition.registered_fourth_signed_readings
end SignedFourthPlacements

section SignedFourthSampling
variable [DecidableEq L]
  (base : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
local notation "panel" => fourthSamplingSite base phase wave U V Z

variable {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {H : L → Type*} {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) panel (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 15000000 in
/-- Retain both original error estimates on their own windows. The signed
equation replaces the price of changing the whole sample by the price
of its residual after the compensating mean. -/
theorem ReachedGaussianPartition.registered_secondary_fourth_mean_signed
    (stage m order p : ℕ) (cost : NativeGridSeedCosts) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (width : h₀^x = base.δ) (step : Pos) (angular left right residualFee : ℝ)
    (price : left+residualFee+right ≤ (cost.meanError 2:ℝ)*base.amplitude^(1/8:ℝ))
    (uLabel : U.label = sampledPrimaryLabel) :
    let d := Real.sqrt (h₀^x)
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let live := base.withMaterialPhases phase wave
    let P := E₀.triangleMean R order p C d
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    E₀.SitewisePrimaryReturn R order p N C par band h₀ d step angular left right →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∀ (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
          OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin (atoms j.1 j.2).count) → ℝ),
    ∀ fresh : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M,
    let W := secondarySiteLatticeWeight atoms fresh waves
    (∀ o : L, let ob := base.chart o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let grid := fun z ↦ ∑ i : ↥E₀.labels, E₀.chargedGridObserverMean R order p C par band i d step ob z
      ∀ z ∈ base.obs o, ∀ k ≤ N, (h₀^x)^k * ‖iteratedFDeriv ℝ k (sampled-grid) z‖ ≤ angular) →
    ∀ {I : Type*} [Fintype I] (T : I → ReachedGaussianTarget R E₀)
      (fields : I → ↥E₀.labels → QuarticMeanField n M) (coeff : I → ℝ) (Q : QuarticMeanField n M),
    (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) →
    (∀ j, E₀.PlacedMaterialGerms R order 1 0 (T j).tensorField (fields j)) →
    Q.field = (∑ j, coeff j • (∑ i, (fields j i).field)) →
    (∀ o z, z ∈ base.obs o →
      meanObservationPrice (P.field ∘ ((base.chart o).symm : X → M)) z N base.δ +
      meanObservationPrice (Q.field ∘ ((base.chart o).symm : X → M)) z N base.δ ≤
        (cost.meanMovement 2:ℝ)*base.amplitude^(-(1/40:ℝ))*base.δ^(-9/2:ℝ)) →
    ∀ residual : L → X → ChartForm X,
    (∀ o : L, let ob := base.chart o
      let changed := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) ob z
      let original := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let strain := chartTensorField ob (linearStrain (I:=IM) base.σ base.reference Q.field)
      EqOn (changed - original + strain) (residual o) ob.target) →
    (∀ o : L, ForcingJet N ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
      (base.chart o).target (base.obs o) (residual o) residualFee) →
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans cost base phase wave stage m U (V.appendModes W) (Z.appendModes B)) := by
  intro d N live P prim grid prior atoms waves fresh W angle I inst T fields coeff Q
    supported germs assembled move residual identity paid B zero mixed
  obtain ⟨cnt,means,sum,reading⟩ :=
    E₀.registered_fourth_signed_readings R order p C d T fields coeff supported germs
  have same : (finiteNormalMean Finset.univ means).field = P.field + Q.field := by
    rw [assembled]
    exact sum
  let frozen := fun (a : L) (z u v : X) ↦ ∑ i : ↥E₀.labels, ∑ l,
    (atoms i l).diagonal (prim i l) (base.chart a) z u v
  let sample := fun (a : L) (z u v : X) ↦ ∑ i : ↥E₀.labels, ∑ l,
    (atoms i l).diagonal (fresh i l) (base.chart a) z u v
  let F := fun (a : L) (z : X) ↦ ∑ i : ↥E₀.labels,
    chartTensorField (base.chart a) (E₀.integratedRoomTensor R order p C par band i d).val z
  have target (a : L) {z : X} (hz : z ∈ base.obs a) : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) (base.center a) base.scale hz
  let correction := fun a => chartTensorField (base.chart a)
    (linearStrain (I:=IM) base.σ base.reference Q.field)
  let physical := fun (a : L) (y u v : X) => F a y u v - correction a y u v
  have atlas (o : L) : base.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (base.atlas.smoothChart o) (base.center o) base.scale
  refine registered_fourth_mean_from_samples base phase wave stage m cost U V Z
    (V.appendModes W) (Z.appendModes B) means sample physical
    (secondary_site_lattice_fourth atoms fresh waves base phase wave U V Z B uLabel zero prior mixed)
    ?_ (fun a z hz => reading a z (target a hz)) ?_
  · intro a z hz
    rw [same]
    have reg (V₀ : QuarticMeanField n M) :
        ContDiffAt ℝ ∞ (V₀.field ∘ ((base.chart a).symm : X → M)) z :=
      (V₀.smooth.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas
        (atlas a) (target a hz))).contDiffAt
    exact (fourthSignedMotion (Real.rpow_nonneg base.positive.le _) N (reg P) (reg Q)).trans
      (move a z hz)
  · intro a z hz k hk u v
    obtain ⟨first,⟨second⟩⟩ := grid atoms angle a z hz k hk u v
    let e := base.chart a
    have here : z ∈ e.target := target a hz
    refine ⟨(left+residualFee)*(‖u‖*‖v‖),right*(‖u‖*‖v‖),?_,?_,?_⟩
    · rw [←add_mul]
      exact mul_le_mul_of_nonneg_right price (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have old : Nonempty (QuarticComponentJet
          (fun y => F a y u v - frozen a y u v) z k base.δ (left*(‖u‖*‖v‖))) := by
        rw [←width]
        simpa only [F,frozen,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply] using first
      have sub : base.obs a ⊆ e.target := fun _ h => target a h
      have unit := ForcingJet.bilinear_component e.open_target sub
        (ForcingJet.neg e.open_target sub (paid a)) u v
      let err := fun y => (-(residual a)) y u v
      have charge : Nonempty (QuarticComponentJet err z k base.δ (residualFee*(‖u‖*‖v‖))) := by
        refine ⟨⟨e.target,e.open_target,here,(unit.smooth _ here).of_le (by simp),?_⟩⟩
        rw [iteratedFDerivWithin_of_isOpen k e.open_target here]
        exact unit.budget.2.2 k hk z hz
      have pair := registered_two_components (Real.rpow_nonneg base.positive.le _)
        old charge (add_mul left residualFee (‖u‖*‖v‖)).symm.le
      refine fourthSignedRestrict e.open_target here ?_ pair
      intro y hy
      have eq : sample a y u v - frozen a y u v + correction a y u v = residual a y u v := by
        have atY := congrArg (fun t : ChartForm X => t u v) (identity a hy)
        simpa only [sample,frozen,correction,Pi.add_apply,Pi.sub_apply,
          ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply] using atY
      change F a y u v - correction a y u v - sample a y u v =
        (F a y u v - frozen a y u v) + -(residual a y u v)
      rw [← eq]
      ring
    · let expected := fun y =>
        (chartTensorField e (panel).demand.val y -
          chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y - F a y) u v
      let wanted := fun y => chartBilinCoefficient e (panel).demand.val u v y -
        quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
          (finiteNormalMean Finset.univ means).field) y - physical a y u v
      have eq : EqOn wanted expected e.target := by
        intro y hy
        have strain := mixed_divided_strain_observer base (finiteNormalMean Finset.univ means)
          e (atlas a) hy
        have val : quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
            (finiteNormalMean Finset.univ means).field) y =
            chartTensorField e (linearStrain (I:=IM) base.σ base.reference
              (finiteNormalMean Finset.univ means).field) y u v :=
          congrArg (fun A : ChartForm X => A u v) strain
        dsimp only [wanted,expected,ContinuousLinearMap.sub_apply,physical]
        rw [val,same,fourthSignedStrain base P Q e y u v]
        change chartBilinCoefficient e (panel).demand.val u v y -
            (chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y u v +
              correction a y u v) - (F a y u v - correction a y u v) =
          chartBilinCoefficient e (panel).demand.val u v y -
            chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y u v -
            F a y u v
        ring
      refine fourthSignedRestrict e.open_target here eq ?_
      rw [← width]
      exact ⟨second⟩

#print axioms ReachedGaussianPartition.registered_secondary_fourth_mean_signed
end SignedFourthSampling

/- The following two lemmas use the column notation of SignedGridReturn. -/
section SignedFourthColumns
open GlobalEmbedding.Upgrade Installation.PolarGap Installation.NativeAccelerationJets
variable {site : Site} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- Flatten the actual simultaneously scaled placement without changing
either the sheet multiplier or the order in its triangle. -/
theorem registered_fourth_signed_assembly {I A : Type*} [Fintype I] [Fintype A] {q : ℕ}
    (d : ℝ) (u : I → ℝ) (P : I → Fin (q+1) → A → QuarticMeanField n M) :
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale (d^m.val) (finiteNormalMean Finset.univ (P j m)))
    let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    combined.field =
      ∑ t : I × Fin (q+1), (u t.1 * d^t.2.val) • (∑ i, (P t.1 t.2 i).field) := by
  intro normal combined
  change (∑ j, u j • ∑ m : Fin (q+1), d^m.val • ∑ i, (P j m i).field) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.smul_sum,smul_smul]

set_option maxHeartbeats 10000000 in
/-- Convert the window price of the signed polynomial discrepancies
into the exact jet consumed by registered_secondary_fourth_mean_signed.
The angular samples and the contributions give regularity directly. -/
theorem ReachedGaussianPartition.registered_fourth_signed_residual
    (order q N : ℕ) (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (frozen : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    {I : Type*} [Fintype I] (d : ℝ) (u : I → ℝ) (T : I → ℕ → ReachedGaussianTarget R E₀)
    (weight : I → ℕ → E₀.registeredSheetIndex R step → ℝ) (o : L) (fee : ℝ) :
    let ob := site.chart o
    let δ : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
    let prior := fun y (i : E₀.registeredSheetIndex R step) =>
      (atoms i.1 i.2).diagonal (frozen i.1 i.2) ob y
    let signed := fun j m y => ∑ i, weight j m i • prior y i
    let poly := fun j m y => ∑ l ∈ Finset.range (q-m+1), d^l •
      ∑ i : ↥E₀.labels, chartTensorField ob ((T j m).contribution R E₀ order 1 l 0 i).val y
    let residual := fun y => ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
      (signed j m.val y - poly j m.val y)
    registeredWindowCost N δ (site.obs o) residual ≤ fee →
    ForcingJet N δ ob.target (site.obs o) residual fee := by
  intro ob δ prior signed poly residual price
  have atlas : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have cp : IsCompact (site.obs o) :=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff o) (site.center o) site.scale
  have sub : site.obs o ⊆ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) (site.center o) site.scale
  have each (j : I) (m : ℕ) : ContDiffOn ℝ ∞ (fun y => signed j m y - poly j m y) ob.target := by
    apply ContDiffOn.sub
    · apply ContDiffOn.sum (s:=(Finset.univ : Finset (E₀.registeredSheetIndex R step)))
      intro i _
      exact ((atoms i.1 i.2).diagonal_smooth (frozen i.1 i.2) ob atlas).const_smul (weight j m i)
    · apply ContDiffOn.sum (s:=Finset.range (q-m+1))
      intro l _
      have p : ContDiffOn ℝ ∞ (fun y => ∑ i : ↥E₀.labels,
          chartTensorField ob ((T j m).contribution R E₀ order 1 l 0 i).val y) ob.target :=
        ContDiffOn.sum fun i _ => (T j m).contribution_regular R E₀ order 1 l 0 i ob atlas
      exact p.const_smul (d^l)
  have sm : ContDiffOn ℝ ∞ residual ob.target := by
    apply ContDiffOn.sum (s:=(Finset.univ : Finset I))
    intro j _
    have col : ContDiffOn ℝ ∞ (fun y => ∑ m : Fin (q+1),
        d^m.val • (signed j m.val y - poly j m.val y)) ob.target :=
      ContDiffOn.sum fun m _ => (each j m.val).const_smul (d^m.val)
    exact col.const_smul (u j)
  exact ((registered_window_jet N δ _ _ residual cp ob.open_target sub sm).1).increase price

#print axioms registered_fourth_signed_assembly
#print axioms ReachedGaussianPartition.registered_fourth_signed_residual

/- This last theorem also uses SignedColumnScale. The parameter par here
controls the actual spacing step/d, so the fourth cell uses the original
par even when its frozen primary was constructed with par.secondary. -/
set_option maxHeartbeats 16000000 in
/-- The value part of the signed mean uses the very same active columns
as registered_signed_normal_total. The two hypotheses on each placement
are the two projections of registered_signed_native. -/
theorem ReachedGaussianPartition.registered_fourth_signed_motion_total
    (order q N : ℕ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step d w : Pos) (spacing : (step:ℝ) = (d:ℝ)*site.amplitude^par.β)
    (one : (d:ℝ) ≤ 1) (bumps : E₀.PhysicalBumps R w)
    (count : ℕ) (sheets : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (seed : E₀.registeredSheetIndex R step → ReachedGaussianTarget R E₀)
    (off : ∀ j, (seed j).registeredVanish R E₀ {x | ¬ E₀.registeredFeedbackLive R step d par.β x j})
    (P : E₀.registeredSheetIndex R step → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M)
    (supp : ∀ j m i, tsupport (P j m i).field ⊆ tsupport (E₀.amplitude R i))
    (germs : ∀ j m, E₀.PlacedMaterialGerms R order 1 0
      ((seed j).registeredSignedStage R E₀ order m.val).tensorField (P j m))
    (A K : Fin (q+1) → ℝ) (nnA : ∀ m, 0 ≤ A m) (nnK : ∀ m, 0 ≤ K m)
    (native : ∀ j m i, (∀ y ∈ (E₀.equation R i).domain,
        ‖(P j m i).field ((site.chart (owner i.val)).symm y)‖ ≤ A m / (d:ℝ)^m.val) ∧
      ForcingJet (N+2) d (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((P j m i).field ∘ ((site.chart (owner i.val)).symm : X → M)))
        (K m / (d:ℝ)^(m.val+1)))
    (u : E₀.registeredSheetIndex R step → ℝ) {η : ℝ} (small : η < 1/2)
    (pos : ∀ i, 0 < u i) (close : ∀ i, |u i - 1| ≤ η/(1-η))
    (o : L) (z : X) (hz : z ∈ site.obs o) (old : X → Y)
    (prior cap : ℝ) (wide : site.δ ≤ d) (bought : meanObservationPrice old z N site.δ ≤ prior) :
    let e := site.chart o
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale ((d:ℝ)^m.val) (finiteNormalMean Finset.univ (P j m)))
    let combined := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    let active := (registeredReturnCount n M L count:ℝ)*(9^n*site.amplitude^(-(blockExponent stage/1024)))
    let value := (physicalMaterialOverlap (n:=n) M L:ℝ) * ∑ m, A m
    let speed := ((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site (N+2):ℝ) /
      (d:ℝ)) * ∑ m, K m
    prior + max (active * value / (1-η)) (((N+3:ℕ):ℝ) * (active * speed / (1-η))) ≤ cap →
      meanObservationPrice old z N site.δ +
        meanObservationPrice (combined.field ∘ (e.symm : X → M)) z N site.δ ≤ cap := by
  classical
  intro e normal combined active value speed cash
  refine registered_fourth_signed_motion_budget N old (combined.field ∘ (e.symm : X → M)) z
    (δ:=site.δ) (v:=(d:ℝ)) (old:=prior) (value:=active * value / (1-η))
    (velocity:=active * speed / (1-η)) (cap:=cap) (Real.rpow_nonneg site.positive.le _)
    wide bought ?_ ?_ cash
  · let x := e.symm z
    let I₀ := E₀.registeredSheetIndex R step
    let live := E₀.registeredFeedbackLive R step d par.β x
    let cost := fun j : I₀ => if live j then value else 0
    have per (j : I₀) : ‖(normal j).field x‖ ≤ cost j := by
      by_cases hj : live j
      · rw [show cost j = value from if_pos hj]
        let fee := fun m : Fin (q+1) => A m / (d:ℝ)^m.val
        have h := E₀.registered_fourth_signed_position R (P j) (fun m => (d:ℝ)^m.val)
          fee w bumps (supp j) (fun m => div_nonneg (nnA m) (pow_nonneg d.property.le _))
          (fun m i => (native j m i).1) x
        have same : (∑ m : Fin (q+1), |(d:ℝ)^m.val| * fee m) = ∑ m, A m := by
          apply Finset.sum_congr rfl
          intro m _
          rw [abs_of_pos (pow_pos d.property _)]
          dsimp only [fee]
          field_simp [d.property.ne'] <;> ring
        rw [same] at h
        exact h
      · have gone (m : Fin (q+1)) (i : ↥E₀.labels) : (P j m i).field x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro seen
          let U := {y | E₀.registeredFeedbackLive R step d par.β y j}
          have cl : IsClosed U := E₀.registered_live_closed R step d par.β j
          have dead := (seed j).registered_stage_off R E₀ order Uᶜ cl.isOpen_compl (off j) m.val
          exact hj (((seed j).registeredSignedStage R E₀ order m.val).registered_normal_support
            R E₀ order U cl dead (P j m) (germs j m) i (supp j m i) seen)
        simp only [cost,if_neg hj,normal,finiteNormalMean,registeredSignedMeanScale,
          Finset.sum_apply,Pi.smul_apply,gone,Finset.sum_const_zero,smul_zero,norm_zero,le_refl]
    have low : η < 1 := by linarith only [small]
    have bound : (∑ j : I₀, (1:ℝ) * cost j) ≤ active * value := by
      have vn : 0 ≤ value := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ => nnA m)
      have cnt : ((Finset.univ.filter live).card:ℝ) ≤ active :=
        E₀.registered_feedback_count R par count w bumps sheets step d spacing x
      simp only [one_mul,cost,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right cnt vn
    have paid := cubature_error_of_relative_gain (fun _ => 1) u low pos
      (fun j => by simpa only [mul_one] using close j) (fun j => (normal j).field x) cost per
    change ‖(∑ j, u j • (normal j).field) x‖ ≤ _
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply]
    exact paid.trans (div_le_div_of_nonneg_right bound (sub_pos.mpr low).le)
  · intro t ht
    exact E₀.registered_signed_normal_total R order q (N+2) par step d w spacing one bumps
      count sheets seed off P supp germs K nnK (fun j m i => (native j m i).2)
      u small pos close o z hz t ht

#print axioms ReachedGaussianPartition.registered_fourth_signed_motion_total

open Metric

set_option maxHeartbeats 14000000 in
/-- On the fourth grid the frozen band uses the secondary exponent, while
the live set uses the actual spacing exponent. Each packed angular pair
has the same room and center in both enumerations. -/
theorem ReachedGaussianPartition.registered_joint_column_off
    (order p : ℕ) (scalar : ℝ) {stage : ℕ} (P : PhysicalFeedbackParameters n stage)
    (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (prim : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (admitted : ∀ i a, E₀.admitsBand R order P.secondary (blockExponent stage)
      (secondaryAmplitude site.amplitude) i a) :
    let d : Pos := ⟨Real.sqrt (secondaryAmplitude site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (site.secondary stage).positive _)⟩
    let band : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage+2*P.secondary.β := Or.inl rfl
    let frozen := fun i : ↥E₀.labels =>
      E₀.chargedGridPrimary R order p scalar P.secondary band i (d:ℝ) step
    let W := secondarySiteLatticeWeight atoms prim (fun _ => site.δ)
    let roomAt := E₀.chargedGridRoom R order step atoms
    let address := E₀.chargedGridPhaseData R order step (d:ℝ) atoms
    ∀ (src : Fin W.weight.count → FixedGaussianMaterial site) (ρ : Fin W.weight.count → ℝ),
    (∀ a, (src a).source = (address a).1 ∧
      (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude R (roomAt a)) ∧
      ∀ y ∈ (src a).body, ∀ k, |(y-(address a).2.1) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)) →
    (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
    (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
    ∀ j : E₀.registeredSheetIndex R step,
      (E₀.registeredSignedColumn R (atoms j.1 j.2) (frozen j.1 j.2) (prim j.1 j.2)).registeredVanish
        R E₀ {x | ¬ E₀.registeredFeedbackLive R step d P.β x j} := by
  classical
  intro d band frozen W roomAt address src ρ located re im
  let I₀ := E₀.registeredSheetIndex R step
  let K := fun j : I₀ => {x | E₀.registeredFeedbackLive R step d P.β x j}
  let held := fun (j : I₀) (V : GlobalSamplingPrimary ((R j.1.val).packet.commonBody) n M) =>
    let G := (atoms j.1 j.2).positions V
    ∀ b, tsupport (G.realPosition b) ⊆ K j ∧ tsupport (G.imagPosition b) ⊆ K j
  have old (j : I₀) : held j (frozen j.1 j.2) := by
    intro b
    let i := j.1
    let loc := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm j.2
    let c := physicalLatticeSite (step:ℝ) loc.2.val
    let e := site.chart (owner i.val)
    have hc : c ∈ (E₀.equation R i).domain :=
      (E₀.buffer i.val).2.trans inter_subset_left
        ((mem_physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step _).mp loc.2.property)
    have hp : 0 < secondaryAmplitude site.amplitude := (site.secondary stage).positive
    let B := E₀.chargedGridBody R order P.secondary (x:=blockExponent stage) hp i loc.1 c
    obtain ⟨_,target,real,imag,support,size⟩ := E₀.charged_grid_position_body R order p scalar
      P.secondary band hp i loc.1 (admitted i loc.1) c hc (((step:ℝ)/(d:ℝ))^n) (atoms i j.2) b
    have body : e.symm '' B ⊆ K j := by
      intro x hx
      refine ⟨support hx,?_⟩
      obtain ⟨y,hy,rfl⟩ := hx
      change ∀ k, |(e (e.symm y)-c) k| ≤ (d:ℝ)*(3/site.amplitude^P.β)
      rw [e.right_inv (target hy),← (secondaryAmplitude_angular site.positive P).1]
      intro k
      refine size (3:ℝ≥0) ?_ y hy k
      intro v hv l
      have q : v ∈ Metric.closedBall (0:X) 2 := (R i.val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v l).trans ((show ‖v‖ ≤ 2 by
        simpa only [Metric.mem_closedBall,dist_zero_right] using q).trans (by norm_num))
    exact ⟨real.trans body,imag.trans body⟩
  let index := Σ j : I₀, Fin 1 × Fin (atoms j.1 j.2).count
  let enum := (Fintype.equivFin index).symm
  let atAngle := fun b : index =>
    let G := (atoms b.1.1 b.1.2).positions (prim b.1.1 b.1.2)
    tsupport (G.realPosition b.2.2) ⊆ K b.1 ∧ tsupport (G.imagPosition b.2.2) ⊆ K b.1
  have packed (a : Fin W.weight.count) : atAngle (enum a) := by
    obtain ⟨home,support,bound⟩ := located a
    have body : (src a).chart.symm '' (src a).body ⊆ K (enum a).1 := by
      intro x hx
      refine ⟨support hx,?_⟩
      obtain ⟨y,hy,rfl⟩ := hx
      have back : site.chart (address a).1 ((src a).chart.symm y) = y := by
        rw [← home]
        exact (src a).chart.right_inv ((src a).target hy)
      change ∀ k, |(site.chart (address a).1 ((src a).chart.symm y) - (address a).2.1) k| ≤
        (d:ℝ)*(3/site.amplitude^P.β)
      rw [back]
      exact bound y hy
    change tsupport (W.weight.realField a) ⊆ K (enum a).1 ∧
      tsupport (W.weight.imagField a) ⊆ K (enum a).1
    rw [re,im]
    have scale (f : M → Y) (hf : tsupport f ⊆ K (enum a).1) :
        tsupport (ρ a • f) ⊆ K (enum a).1 :=
      (tsupport_smul_subset_right (fun _ : M => ρ a) f).trans hf
    exact ⟨scale _ ((src a).real_spec.2.1.trans body),
      scale _ ((src a).imag_spec.2.1.trans body)⟩
  intro j o z hz gone
  have fresh : held j (prim j.1 j.2) := by
    intro b
    obtain ⟨a,ha⟩ := enum.surjective ⟨j,0,b⟩
    have atB := packed a
    rw [ha] at atB
    exact atB
  have atlas : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have dead (V) (hV : held j V) : (atoms j.1 j.2).diagonal V (site.chart o) z = 0 := by
    unfold OriginalAngularAtoms.diagonal
    apply Finset.sum_eq_zero
    intro b _
    exact (((atoms j.1 j.2).positions V).chartMean_eventually_zero_off (site.chart o) atlas (K j)
      (E₀.registered_live_closed R step d P.β j) hV hz gone).self_of_nhds b
  rw [E₀.registered_signed_column_read R (atoms j.1 j.2) (frozen j.1 j.2) (prim j.1 j.2),
    Pi.sub_apply,dead _ (old j),dead _ fresh,sub_zero]

#print axioms ReachedGaussianPartition.registered_joint_column_off

set_option maxHeartbeats 6000000 in
/-- Choose the threshold before the fourth-exit amplitude. The correction
pays for the active columns, the reciprocal packet width in the velocity,
and the common reweighting. The original triangle uses half a unit. -/
theorem exists_registered_fourth_signed_motion (stage N : ℕ) (rooms val vel : ℝ)
    (roomsNN : 0 ≤ rooms) (valNN : 0 ≤ val) (velNN : 0 ≤ vel) :
    ∃ threshold > (0:ℝ), ∀ a > (0:ℝ), a ≤ threshold → a ≤ 1 →
    let e := blockExponent stage
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let δ := secondaryAmplitude a ^ e
    let active := rooms*(9^n*a^(-(e/1024)))
    let unit := a^(-(1/40:ℝ))*δ^(-9/2:ℝ)
    ∀ η value speed prior : ℝ, η < 1/2 →
      value ≤ gain*val → speed ≤ gain*vel/Real.sqrt δ →
      prior ≤ (1/2:ℝ)*unit →
      prior + max (active * value / (1-η)) (((N+3:ℕ):ℝ)*(active * speed / (1-η))) ≤
        3*a^(-(1/40:ℝ))*δ^(-9/2:ℝ) := by
  let mult := ((N+3:ℕ):ℝ)
  let r := rooms * (9:ℝ)^n
  let B := max (r*val) (mult*(r*vel))
  have rp : 0 ≤ r := by dsimp only [r]; positivity
  have mp : 0 ≤ mult := Nat.cast_nonneg _
  have bn : 0 ≤ B := (mul_nonneg rp valNN).trans (le_max_left _ _)
  have cut := fixedSourceThreshold_spec bn (by norm_num : (0:ℝ)<1/40) (by norm_num : (0:ℝ)<1)
  refine ⟨fixedSourceThreshold B (1/40) 1,cut.1,?_⟩
  intro a ha entry small e gain δ active unit η value speed prior tiny v₀ v₁ old
  have raw := cut.2.2 a 1 ha entry one_pos le_rfl 1 le_rfl B bn le_rfl
  have paid : B ≤ a^(-(1/40:ℝ)) := by
    rw [Real.rpow_neg ha.le,← one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ha _)).mpr
    simpa only [one_mul,mul_one,pow_one,mul_comm] using raw
  let u := (4097/4096:ℝ)*e
  have he : 0 < e := blockExponent_pos stage
  have hu : e ≤ u := by dsimp only [u]; linarith only [he]
  have width : δ = a^u := by
    dsimp only [δ,secondaryAmplitude,u]
    rw [← Real.rpow_mul ha.le]
  have hp : 0 < δ := by rw [width]; exact Real.rpow_pos_of_pos ha u
  have smallδ : δ ≤ 1 := width.trans_le (Real.rpow_le_one ha.le small (he.le.trans hu))
  have sq : δ ≤ Real.sqrt δ := by
    have root := (Real.sqrt_le_sqrt smallδ).trans_eq Real.sqrt_one
    exact (Real.sq_sqrt hp.le).symm.le.trans (by
      rw [pow_two]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) root)
  have g : 0 < gain := mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha _) _)
    (Real.rpow_pos_of_pos ha _)
  let c := a^(-(e/1024))
  have cp : 0 < c := Real.rpow_pos_of_pos ha _
  have scale : c * gain / δ ≤ δ^(-9/2:ℝ) := by
    have inv : δ⁻¹ = δ^(-1:ℝ) := by rw [Real.rpow_neg hp.le,Real.rpow_one]
    rw [div_eq_mul_inv,inv]
    dsimp only [gain,c]
    rw [width,← Real.rpow_mul ha.le,← Real.rpow_mul ha.le,← Real.rpow_mul ha.le,
      ← Real.rpow_add ha,← Real.rpow_add ha,← Real.rpow_add ha]
    exact Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [he,hu])
  have total : B * (c * gain / δ) / (1-η) ≤ 2*unit := by
    have h : B * (c * gain / δ) ≤ unit :=
      mul_le_mul paid scale (div_nonneg (mul_pos cp g).le hp.le) (Real.rpow_nonneg ha.le _)
    have un : 0 ≤ unit := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hp.le _)
    apply (div_le_iff₀ (by linarith only [tiny] : (0:ℝ)<1-η)).mpr
    have two : (1:ℝ) ≤ 2*(1-η) := by linarith only [tiny]
    exact h.trans ((le_mul_of_one_le_right un two).trans_eq (by ring))
  have activeEq : active = r*c := (mul_assoc _ _ _).symm
  have den : 0 < 1-η := by linarith only [tiny]
  have nn := div_nonneg (mul_pos cp g).le hp.le
  have valuePay : active * value / (1-η) ≤ 2*unit := by
    refine le_trans ?_ total
    rw [activeEq]
    apply div_le_div_of_nonneg_right _ den.le
    have vd : value ≤ gain*val/δ := v₀.trans
      ((le_div_iff₀ hp).mpr (mul_le_of_le_one_right (mul_nonneg g.le valNN) smallδ))
    refine (mul_le_mul_of_nonneg_left vd (mul_nonneg rp cp.le)).trans ?_
    exact (show r*c*(gain*val/δ) = (r*val)*(c*gain/δ) by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) nn)
  have speedPay : mult*(active * speed / (1-η)) ≤ 2*unit := by
    refine le_trans ?_ total
    rw [activeEq,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ den.le
    have sd : speed ≤ gain*vel/δ := v₁.trans
      (div_le_div_of_nonneg_left (mul_nonneg g.le velNN) hp sq)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left sd (mul_nonneg rp cp.le)) mp).trans ?_
    exact (show mult*(r*c*(gain*vel/δ)) = (mult*(r*vel))*(c*gain/δ) by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) nn)
  have un : 0 ≤ unit := mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hp.le _)
  rw [mul_assoc (3:ℝ)]
  change prior + max _ (mult * _) ≤ 3*unit
  linarith only [old,max_le valuePay speedPay,un]

#print axioms exists_registered_fourth_signed_motion

set_option maxHeartbeats 6000000 in
/-- Fix the chart price and both column bounds before choosing an amplitude.
The resulting inequality is the cash premise of registered_fourth_signed_motion_total
for the packet width √δ and the half-unit payment of the old triangle. -/
theorem exists_registered_fourth_signed_motion_sums
    (stage N count : ℕ) (chart : ℝ≥0) (A₀ K₀ : ℝ) :
    ∃ threshold > (0:ℝ), ∀ site : Site, site.amplitude ≤ threshold →
    secondaryAmplitude site.amplitude ^ blockExponent stage = site.δ →
    let a := site.amplitude
    let e := blockExponent stage
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    ∀ (q : ℕ) (A K : Fin (q+1) → ℝ) (η : ℝ), η < 1/2 →
      (∑ m, A m) ≤ gain*A₀ → (∑ m, K m) ≤ gain*K₀ →
      let active := (registeredReturnCount n M L count:ℝ)*(9^n*a^(-(e/1024)))
      let value := (physicalMaterialOverlap (n:=n) M L:ℝ) * ∑ m, A m
      let speed := ((physicalMaterialOverlap (n:=n) M L:ℝ)*(chart:ℝ) / Real.sqrt site.δ) * ∑ m, K m
      (1/2:ℝ)*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) +
        max (active * value / (1-η)) (((N+3:ℕ):ℝ)*(active * speed / (1-η))) ≤
        3*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ) := by
  let O := (physicalMaterialOverlap (n:=n) M L:ℝ)
  have nn : 0 ≤ O := Nat.cast_nonneg _
  have tr : 0 ≤ O*(chart:ℝ) := mul_nonneg nn chart.2
  obtain ⟨threshold,pos,buy⟩ := exists_registered_fourth_signed_motion (n:=n) stage N
    (registeredReturnCount n M L count:ℝ) (O*|A₀|) (O*(chart:ℝ)*|K₀|)
    (Nat.cast_nonneg _) (mul_nonneg nn (abs_nonneg _)) (mul_nonneg tr (abs_nonneg _))
  refine ⟨threshold,pos,?_⟩
  intro site entry width a e gain q A K η small va vk active value speed
  have gn : 0 ≤ gain := mul_nonneg
    (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    (Real.rpow_nonneg site.positive.le _)
  have val : value ≤ gain*(O*|A₀|) := by
    have h := va.trans (mul_le_mul_of_nonneg_left (le_abs_self A₀) gn)
    exact (mul_le_mul_of_nonneg_left h nn).trans_eq (mul_left_comm O gain |A₀|)
  have vel : speed ≤ gain*(O*(chart:ℝ)*|K₀|)/Real.sqrt site.δ := by
    have h := vk.trans (mul_le_mul_of_nonneg_left (le_abs_self K₀) gn)
    exact (mul_le_mul_of_nonneg_left h (div_nonneg tr (Real.sqrt_nonneg site.δ))).trans_eq
      (by ring)
  have paid := buy site.amplitude site.positive entry site.small η value speed
    ((1/2:ℝ)*a^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)) small val
  rw [width] at paid
  exact paid vel (mul_assoc (1/2:ℝ) _ _).le

#print axioms exists_registered_fourth_signed_motion_sums

end SignedFourthColumns

open GlobalEmbedding.Upgrade Installation.PolarGap Installation.NativeAccelerationJets

section SignedFourthFinish
variable [DecidableEq L]
  (base : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
local notation "panel" => fourthSamplingSite base phase wave U V Z

variable {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {H : L → Type*} {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) panel (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 30000000 in
/-- Finish the fourth return using the very witnesses of registered_signed_upgrade_at.
The residual price is taken after the signed sum. Every choice of waves uses the
same rescaling of the same repaired positions. -/
theorem ReachedGaussianPartition.registered_secondary_fourth_mean_from_upgrade
    (stage N order p q : ℕ) (cost : NativeGridSeedCosts) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (width : h₀^x = base.δ) (step : Pos) (angular left right residualFee : ℝ)
    (price : left+residualFee+right ≤ (cost.meanError 2:ℝ)*base.amplitude^(1/8:ℝ))
    (uLabel : U.label = sampledPrimaryLabel)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (repaired : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M)
    (u : E₀.registeredSheetIndex R step → ℝ)
    (fields : E₀.registeredSheetIndex R step → Fin (q+1) → ↥E₀.labels → QuarticMeanField n M) :
    let d := Real.sqrt (h₀^x)
    let live := base.withMaterialPhases phase wave
    let prim := fun i : ↥E₀.labels => E₀.chargedGridPrimary R order p C par band i d step
    let I₀ := E₀.registeredSheetIndex R step
    let loc := fun i : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R i.1 step)).symm i.2
    let c := fun i : I₀ => physicalLatticeSite (step:ℝ) (loc i).2.val
    let strength := fun i : I₀ => E₀.actualStrength R order p C i.1 (loc i).1 d (c i)
    let column := fun j : I₀ => E₀.registeredSignedColumn R (atoms j.1 j.2)
      (prim j.1 j.2) (repaired j.1 j.2)
    let history := fun j => (column j).registeredSignedStage R E₀ order
    let weight := fun j m (i : I₀) =>
      (history j m).densityRead R E₀ order 1 0 i.1 (loc i).1 (c i) / strength i
    let normal := fun j => finiteNormalMean Finset.univ (fun m : Fin (q+1) =>
      registeredSignedMeanScale (d^m.val) (finiteNormalMean Finset.univ (fields j m)))
    let Q := finiteNormalMean Finset.univ (fun j => registeredSignedMeanScale (u j) (normal j))
    let fresh := fun i l => (repaired i l).reweight (fun _ => u ⟨i,l⟩)
    let residual := fun (o : L) (y : X) =>
      let ob := base.chart o
      ∑ j, u j • ∑ m : Fin (q+1), d^m.val •
        ((∑ i : I₀, weight j m.val i • (atoms i.1 i.2).diagonal (prim i.1 i.2) ob y) -
          ∑ l ∈ Finset.range (q-m.val+1), d^l • ∑ i : ↥E₀.labels,
            chartTensorField ob ((history j m.val).contribution R E₀ order 1 l 0 i).val y)
    E₀.SitewisePrimaryReturn R order p N C par band h₀ d step angular left right →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    (∀ o : L, let ob := base.chart o
      let sampled := fun z => ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let grid := fun z => ∑ i : ↥E₀.labels, E₀.chargedGridObserverMean R order p C par band i d step ob z
      ∀ z ∈ base.obs o, ∀ k ≤ N, (h₀^x)^k * ‖iteratedFDeriv ℝ k (sampled-grid) z‖ ≤ angular) →
    (∀ j m i, tsupport (fields j m i).field ⊆ tsupport (E₀.amplitude R i)) →
    (∀ j (m : Fin (q+1)), E₀.PlacedMaterialGerms R order 1 0 (history j m.val).tensorField (fields j m)) →
    (∀ o : L, let ob := base.chart o
      let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
      let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms prim).val
      let strain := chartTensorField ob (linearStrain (I:=IM) base.σ base.reference Q.field)
      EqOn (changed - original + strain) (residual o) ob.target) →
    (∀ o, registeredWindowCost N ⟨base.δ,Real.rpow_pos_of_pos base.positive _⟩
      (base.obs o) (residual o) ≤ residualFee) →
    (∀ o z, z ∈ base.obs o →
      meanObservationPrice ((E₀.triangleMean R order p C d).field ∘
        ((base.chart o).symm : X → M)) z N base.δ +
      meanObservationPrice (Q.field ∘ ((base.chart o).symm : X → M)) z N base.δ ≤
        (cost.meanMovement 2:ℝ)*base.amplitude^(-(1/40:ℝ))*base.δ^(-9/2:ℝ)) →
    ∀ waves : (Σ j : I₀, Fin (atoms j.1 j.2).count) → ℝ,
    let W := secondarySiteLatticeWeight atoms fresh waves
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans cost base phase wave stage N U (V.appendModes W) (Z.appendModes B)) := by
  intro d live prim I₀ loc c strength column history weight normal Q fresh residual
    grid prior angle supp germs identity window motion waves W B zero mixed
  have grade := (quarticFeedbackBase_values N (nativeGridFeedbackDepth n stage)).2.2
  refine ReachedGaussianPartition.registered_secondary_fourth_mean_signed
    base phase wave U V Z R E₀ stage N order p cost C par (x:=x) (h₀:=h₀) band width step
    angular left right residualFee price uLabel (by rw [grade]; exact grid)
    prior atoms waves fresh (by rw [grade]; exact angle)
    (fun t : I₀ × Fin (q+1) => history t.1 t.2.val)
    (fun t => fields t.1 t.2) (fun t => u t.1 * d^t.2.val) Q
    (fun t => supp t.1 t.2) (fun t => germs t.1 t.2)
    (registered_fourth_signed_assembly d u fields) (by rw [grade]; exact motion)
    residual ?_ ?_ B zero mixed
  · intro o
    let ob := base.chart o
    have eq : EqOn (chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val -
        chartTensorField ob (E₀.registeredGridTensor R order step atoms prim).val +
        chartTensorField ob (linearStrain (I:=IM) base.σ base.reference Q.field))
        (residual o) ob.target := identity o
    rw [E₀.registered_grid_tensor_chart R order step atoms fresh ob,
      E₀.registered_grid_tensor_chart R order step atoms prim ob] at eq
    exact eq
  · rw [grade]
    exact fun o => E₀.registered_fourth_signed_residual R order q N step atoms prim
      d u history weight o residualFee (window o)

#print axioms ReachedGaussianPartition.registered_secondary_fourth_mean_from_upgrade
end SignedFourthFinish

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
