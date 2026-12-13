import CriticalEmbedding.Feedback.PrimaryMeasurements
import CriticalEmbedding.Feedback.SecondarySpectrum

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

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Correction.IntegerCarriers

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

/-- The two scalar errors can be purchased on unrelated open windows.
The new fourth tensor is read only on the target of the observing chart. -/
theorem registered_fourth_mean_from_samples [DecidableEq L] {cnt : ℕ}
    (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (stage m : ℕ)
    (cost : NativeGridSeedCosts) (U V Z V' Z' : Weight) (means : Fin cnt → QuarticMeanField n M)
    (sample physical : L → X → X → X → ℝ) :
    let live := site.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let T' := mixedFourthZeroTensor live U V' Z'
    let order := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let P := finiteNormalMean Finset.univ means
    (∀ a z u v, z ∈ (site.chart a).target →
      chartBilinCoefficient (site.chart a) T'.val u v z =
        chartBilinCoefficient (site.chart a) T.val u v z - sample a z u v) →
    (∀ a z, z ∈ site.obs a →
      meanObservationPrice (P.field ∘ ((site.chart a).symm : X → M)) z order site.δ ≤
        (cost.meanMovement 2:ℝ)*site.amplitude^(-(1/40:ℝ))*site.δ^(-9/2:ℝ)) →
    (∀ a z, z ∈ site.obs a → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
      IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i)) →
    (∀ a z, z ∈ site.obs a → ∀ k ≤ order, ∀ u v : X, ∃ left right : ℝ,
      left+right ≤ ((cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ))*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y ↦ physical a y u v - sample a y u v) z k site.δ left) ∧
      Nonempty (QuarticComponentJet (fun y ↦ chartBilinCoefficient (site.chart a) T.val u v y -
        quarticPacketComponent (site.chart a) u v
          (linearStrain (I:=IM) site.slope site.G P.field) y - physical a y u v) z k site.δ right)) →
    Nonempty (CommonGridFourthNormalMeans cost site phase wave stage m U V' Z') := by
  intro live T T' order P eq movement reading errors
  refine ⟨⟨cnt,means,movement,reading,?_⟩⟩
  intro a z hz k hk u v
  have ht : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
  obtain ⟨left,right,price,first,second⟩ := errors a z hz k hk u v
  refine registered_scalar_remainders (Real.rpow_nonneg site.positive.le _)
    (site.chart a).open_target ht ?_ price first second
  intro y hy
  change chartBilinCoefficient (site.chart a) T'.val u v y -
      quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G P.field) y =
    (physical a y u v - sample a y u v) +
      (chartBilinCoefficient (site.chart a) T.val u v y -
        quarticPacketComponent (site.chart a) u v (linearStrain (I:=IM) site.slope site.G P.field) y -
          physical a y u v)
  rw [eq a y u v hy]
  ring

section FreshLattice
variable {I : Type*} [Fintype I] {angle : I → Type*} [∀ i, MeasurableSpace (angle i)]
  {law : ∀ i, Measure (angle i)} {points : I → ℕ}
  (atoms : ∀ i, Fin (points i) → OriginalAngularAtoms (law i))
  (prim : ∀ i, Fin (points i) → GlobalSamplingPrimary (angle i) n M)
  (waves : (Σ j : (Σ i : I, Fin (points i)), Fin (atoms j.1 j.2).count) → ℝ)

def secondarySiteLatticeWeight : Weight :=
  ⟨originalSiteLatticeWeight atoms prim waves,secondaryRegisterLabel⟩

/-- No primitivity or phase separation hypothesis is imposed on the
sample positions. The register itself distinguishes the physical atoms. -/
theorem secondary_site_lattice_diagonal (φ : Key → X → ℝ) (wave : Key → ℝ)
    (e : OpenPartialHomeomorph M X) (z u v : X) :
    let W := secondarySiteLatticeWeight atoms prim waves
    W.observedGram W φ wave e z u v =
      ∑ i, ∑ l, (atoms i l).diagonal (prim i l) e z u v := by
  intro W
  refine (secondary_register_gram (originalSiteLatticeWeight atoms prim waves) φ wave e z u v).trans ?_
  simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using
    originalLatticeWeight_registered_zero (I₁:=Σ i : I, Fin (points i)) (angle:=fun j ↦ angle j.1)
      (law₁:=fun j ↦ law j.1) (points:=fun _ ↦ 1)
      (fun j ↦ atoms j.1 j.2) (fun j _ ↦ prim j.1 j.2) (fun a ↦ waves ⟨a.1,a.2.2⟩)
      (φ ∘ Sum.swap) (wave ∘ Sum.swap) e z u v

/-- For the selected lists, all the charge hypotheses follow from the
sources of the quadratic and mixed cubic words. The old cubic list may
contain old primary resonances. -/
theorem secondary_site_lattice_fourth (site : Site) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U V Z H : Weight) (uLabel : U.label = sampledPrimaryLabel) (zero : H.weight.mean = 0) :
    let live := site.withMaterialPhases phase wave
    let W := secondarySiteLatticeWeight atoms prim waves
    (∀ i, ∃ (b : L) (p : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet p 2 O (live.forcing U U U 0 b)) →
    (∀ i, ∃ (b : L) (p : Finset Key) (O : Set X),
      H.label i ∈ selectedReturnWordSet p 3 O (live.forcing U W U 1 b)) →
    ∀ a z u v, z ∈ (site.chart a).target →
      chartBilinCoefficient (site.chart a)
        (mixedFourthZeroTensor live U (V.appendModes W) (Z.appendModes H)).val u v z =
      chartBilinCoefficient (site.chart a) (mixedFourthZeroTensor live U V Z).val u v z -
        ∑ i, ∑ l, (atoms i l).diagonal (prim i l) (site.chart a) z u v := by
  intro live W selected mixed a z u v hz
  have low (i : Fin U.weight.count) : secondaryRegisterCharge (U.label i) = 0 := by
    rw [uLabel]
    exact secondaryRegisterCharge_primary i
  have high (i : Fin W.weight.count) : secondaryRegisterCharge (W.label i) ≠ 0 :=
    (secondaryRegisterCharge_secondary i).trans_ne one_ne_zero
  have quadratic (i : Fin V.weight.count) : secondaryRegisterCharge (V.label i) = 0 := by
    obtain ⟨b,p,O,hit⟩ := selected i
    exact selected_quadratic_uncharged live U low b p O (V.label i) hit
  have cubic (i : Fin H.weight.count) : secondaryRegisterCharge (H.label i) ≠ 0 := by
    obtain ⟨b,p,O,hit⟩ := mixed i
    exact selected_mixed_cubic_charged live U W low high rfl b p O (H.label i) hit
  exact (secondary_fourth_tensor_read site phase wave U V Z W H rfl zero
    secondaryRegisterCharge low quadratic high cubic a z u v hz).trans
      (congrArg (chartBilinCoefficient (site.chart a) (mixedFourthZeroTensor live U V Z).val u v z - ·)
        (secondary_site_lattice_diagonal atoms prim waves (live.phase a) (live.wavelength a)
          (site.chart a) z u v))

#print axioms secondary_site_lattice_diagonal
#print axioms secondary_site_lattice_fourth
#print axioms registered_fourth_mean_from_samples

end FreshLattice
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

section Owner
variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
  {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

private theorem registered_triangle_delta (order k : ℕ) (C : ℝ) (i : ↥E₀.labels) :
    let N := E₀.equation R i
    let T := E₀.sharedTargets R order C k
    let δ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
      T.tensorField (if k = 0 then C else 0) 0
    ContDiffOn ℝ ∞ δ N.domain := by
  intro N T δ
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
  let broad := if k = 0 then C else 0
  have chosen := room.packet.spatial_table_selected_field (site:=site) (i:=owner i.val)
    room.haar room.compact room.active Metric.isOpen_ball room.subset
    (materialChartPart e (E₀.part i)) (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
    room.signed (E₀.table R order i) T.tensorField broad
  exact (room.packet.selected_table_zero_price N (E₀.cover R i) (E₀.table R order i)
    T.tensorField broad room.subset room.signed reg chosen).2.1

private theorem registered_triangle_placement (order p : ℕ) (C : ℝ) (j : Fin (p+1))
    (i : ↥E₀.labels) (a : ℝ) :
    let e := site.chart (owner i.val)
    let field := a • (E₀.triangleFields R order p C j i).field
    ∃ «D» : NormalMeanChart S h site.G e site.slope,
      tsupport field ⊆ e.symm '' «D».support ∧
      (∀ z ∈ «D».domain, field ∘ (e.symm : X → M) =ᶠ[𝓝 z] «D».position) ∧
      (∀ z ∈ «D».domain, ∀ b ∈ («D».row z).ker, «D».forcing z b = 0) := by
  intro e field
  let N := E₀.equation R i
  let T := E₀.sharedTargets R order C j.val
  let δ := N.materialMeanDifference (E₀.cover R i) (E₀.table R order i)
    T.tensorField (if j.val = 0 then C else 0) 0
  let cut := materialChartPart e (E₀.part i)
  let force := fun z ↦ -(cut z • δ z)
  have regular : ContDiffOn ℝ ∞ force N.domain :=
    ((E₀.charts i).1.contDiffOn.smul (registered_triangle_delta R E₀ order j.val C i)).neg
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
  · have support : tsupport field ⊆ tsupport (E₀.triangleFields R order p C j i).field := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro x hx
      apply subset_tsupport
      intro zero
      apply hx
      change a • (E₀.triangleFields R order p C j i).field x = 0
      rw [zero,smul_zero]
    intro x hx
    have mem := E₀.triangleFields_support R order p C j i (support hx)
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
    filter_upwards [E₀.triangleFields_germs R order p C j i z hN,
      N.openDomain.mem_nhds hN] with y hy inside
    have coefficient : metricRowCoefficient (N.metric y) (N.row y) (a • force y) =
        a • metricRowCoefficient (N.metric y) (N.row y) (force y) := by
      ext b
      simp only [metricRowCoefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
    change a • (E₀.triangleFields R order p C j i).field (e.symm y) =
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
      (E₀.table R order i) T.tensorField (if j.val = 0 then C else 0) 0 z hz b hb
    change a * (-(cut z * δ z b)) = 0
    rw [gone,mul_zero,neg_zero,mul_zero]

/-- The same triangular field supplies finite normal readings for every
observation. In particular there is no need to buy higher receiver jets
on the last return or to introduce a second family of normal positions. -/
theorem ReachedGaussianPartition.registered_triangle_readings (order p : ℕ) (C d : ℝ) :
    ∃ (cnt : ℕ) (means : Fin cnt → QuarticMeanField n M),
      (finiteNormalMean Finset.univ means).field = (E₀.triangleMean R order p C d).field ∧
      ∀ a z, z ∈ (site.chart a).target → ∃ (O : Set X) (read : Fin cnt → X → X → X → ℝ),
        IsOpen O ∧ z ∈ O ∧ ∀ i, NormalMeanReading site.G (site.chart a) site.slope (means i) O (read i) := by
  let index := Fin (p+1) × ↥E₀.labels
  let cnt := Fintype.card index
  let name : Fin cnt ≃ index := (Fintype.equivFin index).symm
  let e := fun a : Fin cnt ↦ site.chart (owner (name a).2.val)
  let F := E₀.triangleFields R order p C
  let means := fun a : Fin cnt ↦
    let V := F (name a).1 (name a).2
    let gain := d^(name a).1.val
    (⟨gain • V.field,V.smooth.const_smul gain⟩ : QuarticMeanField n M)
  have placed (a : Fin cnt) :
      ∃ «D» : NormalMeanChart S h site.G (e a) site.slope,
        tsupport (means a).field ⊆ (e a).symm '' «D».support ∧
        (∀ z ∈ «D».domain, (means a).field ∘ ((e a).symm : X → M) =ᶠ[𝓝 z] «D».position) ∧
        (∀ z ∈ «D».domain, ∀ b ∈ («D».row z).ker, «D».forcing z b = 0) :=
    registered_triangle_placement R E₀ order p C (name a).1 (name a).2 (d^(name a).1.val)
  choose «D» support germs kills using placed
  refine ⟨cnt,means,?_,?_⟩
  · let f := fun a : index ↦ d^a.1.val • (F a.1 a.2).field
    change (∑ a, f (name a)) = _
    rw [name.sum_comp]
    change (∑ a : Fin (p+1) × ↥E₀.labels, f a) = _
    rw [Fintype.sum_prod_type]
    change (∑ j : Fin (p+1), ∑ i : ↥E₀.labels, d^j.val • (F j i).field) =
      ∑ j : Fin (p+1), d^j.val • (∑ i : ↥E₀.labels, (F j i).field)
    simp only [Finset.smul_sum]
  · intro a z hz
    have maximal (b : L) : site.chart b ∈ maximalAtlas IM ∞ M :=
      nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
    have smoothG : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
      (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
        contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
    obtain ⟨O,read,op,mem,_,seen⟩ := exists_observer_normal_readings_of_placed
      (smoothG.of_le (by simp)) e (fun l ↦ maximal (owner (name l).2.val))
      (fun _ ↦ h) «D» means support germs kills (site.chart a) (maximal a) z hz
    exact ⟨O,read,op,mem,seen⟩

#print axioms ReachedGaussianPartition.registered_triangle_readings
end Owner
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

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

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ⊕ℕ)
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Site" => MixedPhysicalSite Key L n M

/-- The fourth tensor becomes the demand only during the construction
of the second lattice. Neither the background map nor its slope changes. -/
def fourthSamplingSite (base : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight) : Site :=
  { base with demand := mixedFourthZeroTensor (base.withMaterialPhases phase wave) U V Z }

section FourthSampling
variable [DecidableEq L]
  (base : Site) (phase : Key → M → ℝ) (wave : Key → ℝ) (U V Z : Weight)
local notation "panel" => fourthSamplingSite base phase wave U V Z

variable {owner : M → L} {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
  {H : L → Type*} {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) panel (owner x) tensor metric
    (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- Apply the spatial and angular return at its own sampling amplitude.
Only its actual observations have to agree in width with the exit site.
The two prices are absolute errors, with no first-stage power attached. -/
theorem ReachedGaussianPartition.registered_secondary_fourth_mean
    (stage m order p : ℕ) (cost : NativeGridSeedCosts) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (width : h₀^x = base.δ) (step : Pos) (angular left right : ℝ)
    (price : left+right ≤ (cost.meanError 2:ℝ)*base.amplitude^(1/8:ℝ))
    (uLabel : U.label = sampledPrimaryLabel) :
    let d := Real.sqrt (h₀^x)
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let live := base.withMaterialPhases phase wave
    let P := E₀.triangleMean R order p C d
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    E₀.SitewisePrimaryReturn R order p N C par band h₀ d step angular left right →
    (∀ a z, z ∈ base.obs a →
      meanObservationPrice (P.field ∘ ((base.chart a).symm : X → M)) z N base.δ ≤
        (cost.meanMovement 2:ℝ)*base.amplitude^(-(1/40:ℝ))*base.δ^(-9/2:ℝ)) →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 b)) →
    ∀ (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
          OriginalAngularAtoms (E₀.gaussian R order i).law₀)
      (waves : (Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin (atoms j.1 j.2).count) → ℝ),
    let W := secondarySiteLatticeWeight atoms prim waves
    (∀ o : L, let ob := base.chart o
      let sampled := fun z ↦ ∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) ob z
      let grid := fun z ↦ ∑ i : ↥E₀.labels, E₀.chargedGridObserverMean R order p C par band i d step ob z
      ∀ z ∈ base.obs o, ∀ k ≤ N, (h₀^x)^k * ‖iteratedFDeriv ℝ k (sampled-grid) z‖ ≤ angular) →
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans cost base phase wave stage m U (V.appendModes W) (Z.appendModes B)) := by
  intro d N live P prim grid move prior atoms waves W angle B zero mixed
  obtain ⟨cnt,means,same,reading⟩ := E₀.registered_triangle_readings R order p C d
  let sample := fun (a : L) (z u v : X) ↦ ∑ i : ↥E₀.labels, ∑ l,
    (atoms i l).diagonal (prim i l) (base.chart a) z u v
  let F := fun (a : L) (z : X) ↦ ∑ i : ↥E₀.labels,
    chartTensorField (base.chart a) (E₀.integratedRoomTensor R order p C par band i d).val z
  have target (a : L) {z : X} (hz : z ∈ base.obs a) : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) (base.center a) base.scale hz
  refine registered_fourth_mean_from_samples base phase wave stage m cost U V Z
    (V.appendModes W) (Z.appendModes B) means sample (fun a y u v ↦ F a y u v)
    (secondary_site_lattice_fourth atoms prim waves base phase wave U V Z B uLabel zero prior mixed)
    ?_ (fun a z hz ↦ reading a z (target a hz)) ?_
  · intro a z hz
    rw [same]
    exact move a z hz
  · intro a z hz k hk u v
    obtain ⟨first,⟨second⟩⟩ := grid atoms angle a z hz k hk u v
    refine ⟨left*(‖u‖*‖v‖),right*(‖u‖*‖v‖),?_,?_,?_⟩
    · rw [←add_mul]
      exact mul_le_mul_of_nonneg_right price (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [←width]
      simpa only [F,sample,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply] using first
    · let e := base.chart a
      let expected := fun y ↦
        (chartTensorField e (panel).demand.val y -
          chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y - F a y) u v
      let wanted := fun y ↦ chartBilinCoefficient e (panel).demand.val u v y -
        quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
          (finiteNormalMean Finset.univ means).field) y - F a y u v
      let O := second.window ∩ e.target
      have opened : IsOpen O := second.isOpen.inter e.open_target
      have mem : z ∈ O := ⟨second.mem,target a hz⟩
      have eq : EqOn wanted expected O := by
        intro y hy
        have strain := mixed_divided_strain_observer base P e
          (nativeChart_mem_maximalAtlas (base.atlas.smoothChart a) (base.center a) base.scale) hy.2
        have val : quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
            (finiteNormalMean Finset.univ means).field) y =
            chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y u v := by
          rw [same]
          exact congrArg (fun A : ChartForm X ↦ A u v) strain
        dsimp only [wanted,expected,ContinuousLinearMap.sub_apply]
        rw [val]
        all_goals rfl
      change Nonempty (QuarticComponentJet wanted z k base.δ _)
      refine ⟨⟨O,opened,mem,?_,?_⟩⟩
      · exact (second.reg.mono (show O ⊆ second.window from inter_subset_left)).congr_of_mem
          (fun _ hy ↦ eq hy) mem
      · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem,←width]
        exact second.restrict_bound opened mem

#print axioms ReachedGaussianPartition.registered_secondary_fourth_mean

set_option maxHeartbeats 5500000 in
/-- All angles use the very same new placement in the signed spectrum,
the sampled diagonal and the mixed label test. The old quadrature estimate
is retained and only the *sum* of the diagonal changes is charged. -/
theorem ReachedGaussianPartition.registered_secondary_fourth_mean_changed
    (stage m order p : ℕ) (cost : NativeGridSeedCosts) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β)
    (width : h₀^x = base.δ) (step : Pos) (angular left right changeFee : ℝ)
    (price : left+changeFee+right ≤ (cost.meanError 2:ℝ)*base.amplitude^(1/8:ℝ))
    (uLabel : U.label = sampledPrimaryLabel) :
    let d := Real.sqrt (h₀^x)
    let N := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) 2
    let live := base.withMaterialPhases phase wave
    let P := E₀.triangleMean R order p C d
    let prim := fun i ↦ E₀.chargedGridPrimary R order p C par band i d step
    E₀.SitewisePrimaryReturn R order p N C par band h₀ d step angular left right →
    (∀ a z, z ∈ base.obs a →
      meanObservationPrice (P.field ∘ ((base.chart a).symm : X → M)) z N base.δ ≤
        (cost.meanMovement 2:ℝ)*base.amplitude^(-(1/40:ℝ))*base.δ^(-9/2:ℝ)) →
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
    (∀ a z, z ∈ base.obs a → ∀ k ≤ N, ∀ u v : X,
      Nonempty (QuarticComponentJet (fun y =>
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (prim i l) (base.chart a) y u v) -
        (∑ i : ↥E₀.labels, ∑ l, (atoms i l).diagonal (fresh i l) (base.chart a) y u v))
        z k base.δ (changeFee*(‖u‖*‖v‖)))) →
    ∀ (B : Weight), B.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset Key) (O : Set X),
      B.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    Nonempty (CommonGridFourthNormalMeans cost base phase wave stage m U (V.appendModes W) (Z.appendModes B)) := by
  intro d N live P prim grid move prior atoms waves fresh W angle changePrice B zero mixed
  obtain ⟨cnt,means,same,reading⟩ := E₀.registered_triangle_readings R order p C d
  let frozen := fun (a : L) (z u v : X) ↦ ∑ i : ↥E₀.labels, ∑ l,
    (atoms i l).diagonal (prim i l) (base.chart a) z u v
  let sample := fun (a : L) (z u v : X) ↦ ∑ i : ↥E₀.labels, ∑ l,
    (atoms i l).diagonal (fresh i l) (base.chart a) z u v
  let F := fun (a : L) (z : X) ↦ ∑ i : ↥E₀.labels,
    chartTensorField (base.chart a) (E₀.integratedRoomTensor R order p C par band i d).val z
  have target (a : L) {z : X} (hz : z ∈ base.obs a) : z ∈ (base.chart a).target :=
    nativeOuterCutoff_support_in_chart (base.atlas.supportCutoff a) (base.center a) base.scale hz
  refine registered_fourth_mean_from_samples base phase wave stage m cost U V Z
    (V.appendModes W) (Z.appendModes B) means sample (fun a y u v ↦ F a y u v)
    (secondary_site_lattice_fourth atoms fresh waves base phase wave U V Z B uLabel zero prior mixed)
    ?_ (fun a z hz ↦ reading a z (target a hz)) ?_
  · intro a z hz
    rw [same]
    exact move a z hz
  · intro a z hz k hk u v
    obtain ⟨first,⟨second⟩⟩ := grid atoms angle a z hz k hk u v
    refine ⟨(left+changeFee)*(‖u‖*‖v‖),right*(‖u‖*‖v‖),?_,?_,?_⟩
    · rw [←add_mul]
      exact mul_le_mul_of_nonneg_right price (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · have old : Nonempty (QuarticComponentJet
          (fun y => F a y u v - frozen a y u v) z k base.δ (left*(‖u‖*‖v‖))) := by
        rw [←width]
        simpa only [F,frozen,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sub_apply] using first
      have diff : Nonempty (QuarticComponentJet
          (fun y => frozen a y u v - sample a y u v) z k base.δ (changeFee*(‖u‖*‖v‖))) :=
        changePrice a z hz k hk u v
      have pair := registered_two_components (Real.rpow_nonneg base.positive.le _)
        old diff (le_of_eq (add_mul left changeFee (‖u‖*‖v‖)).symm)
      rw [show ((fun y => F a y u v - frozen a y u v) +
          (fun y => frozen a y u v - sample a y u v)) =
          (fun y => F a y u v - sample a y u v) by
        funext y
        exact sub_add_sub_cancel _ _ _] at pair
      exact pair
    · let e := base.chart a
      let expected := fun y ↦
        (chartTensorField e (panel).demand.val y -
          chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y - F a y) u v
      let wanted := fun y ↦ chartBilinCoefficient e (panel).demand.val u v y -
        quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
          (finiteNormalMean Finset.univ means).field) y - F a y u v
      let O := second.window ∩ e.target
      have opened : IsOpen O := second.isOpen.inter e.open_target
      have mem : z ∈ O := ⟨second.mem,target a hz⟩
      have eq : EqOn wanted expected O := by
        intro y hy
        have strain := mixed_divided_strain_observer base P e
          (nativeChart_mem_maximalAtlas (base.atlas.smoothChart a) (base.center a) base.scale) hy.2
        have val : quarticPacketComponent e u v (linearStrain (I:=IM) base.slope base.G
            (finiteNormalMean Finset.univ means).field) y =
            chartTensorField e (linearStrain (I:=IM) base.σ base.reference P.field) y u v := by
          rw [same]
          exact congrArg (fun A : ChartForm X ↦ A u v) strain
        dsimp only [wanted,expected,ContinuousLinearMap.sub_apply]
        rw [val]
        all_goals rfl
      change Nonempty (QuarticComponentJet wanted z k base.δ _)
      refine ⟨⟨O,opened,mem,?_,?_⟩⟩
      · exact (second.reg.mono (show O ⊆ second.window from inter_subset_left)).congr_of_mem
          (fun _ hy ↦ eq hy) mem
      · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k mem,←width]
        exact second.restrict_bound opened mem

#print axioms ReachedGaussianPartition.registered_secondary_fourth_mean_changed
end FourthSampling
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
