import CriticalEmbedding.Feedback.FundedTangentJets
import CriticalEmbedding.Feedback.FundedOwnerPositions

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical

section FundedFourthOperator
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedFourthOperatorFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedFourthOperatorFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

variable {idx Room M : Type*} {S : Type} {n q : ℕ}
  [Fintype idx] [DecidableEq idx] [Fintype Room]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "V" => CriticalEmbedding.E q
local notation "Form" => ChartForm X

/-- A pullback is linear in the tensor when its two vector slots are fixed. -/
private def fundedRoomPull (D : X →L[ℝ] X) : Form →L[ℝ] Form :=
  ((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X))
    ((ContinuousLinearMap.compL ℝ X X ℝ).flip D)).comp
      ((ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip D)

private theorem fundedRoomPull_bound (D : X →L[ℝ] X) (T : Form) :
    ‖fundedRoomPull D T‖ ≤ ‖D‖^2*‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖T (D u) (D v)‖ ≤ _
  calc
    _ ≤ (‖T‖ * ‖D u‖) * ‖D v‖ := ((T (D u)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))
    _ ≤ (‖T‖ * (‖D‖*‖u‖)) * (‖D‖*‖v‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)) (D.le_opNorm _)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Priced solely from the fixed atlas. In the reverse transition the
owner point is the source observation and the observer body is the
destination window. -/
def fundedReturnOverlap (ag : BufferedScalarAtlas idx n M) : ℝ :=
  ag.integerPacketTransitionCost ag.observationBody
    (fun i ↦ (ag.compact_observationBody i).isClosed) ag.observationBody_subset_source 0

variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))

/-- A room responds linearly to a chart tensor. The physical cutoff,
frame, row inverse and both pullback slots vary with the observation. -/
private def fundedRoomMap (l : Room) (a : idx) (z : X) : Form →L[ℝ] Y :=
  let ob := site.chart a
  let e := owner l
  let x := ob.symm z
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
  let H := (integerFeedbackStressRead (N l).stress).comp (fundedRoomPull D)
  let J := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ((N l).frame p).comp (J.comp ((-1/2:ℝ) •
    (((ContinuousLinearMap.compL ℝ V S ℝ).flip R).comp (part l x • H))))

/-- The operator of the actual partition, with all masks inside the sum. -/
def fundedReturnOperator (a : idx) (z : X) : Form →L[ℝ] Y :=
  ∑ l, fundedRoomMap site chart part N l a z

theorem fundedReturnOperator_apply {T : SymmetricTensorSection (I:=IM) (M:=M)}
    {returned : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner N T returned)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target) :
    (finiteNormalMean Finset.univ returned).field ((site.chart a).symm z) =
      fundedReturnOperator site chart part N a z (chartTensorField (site.chart a) T.val z) := by
  let ob := site.chart a
  let x := ob.symm z
  change (∑ l, (returned l).field) x =
    (∑ l, fundedRoomMap site chart part N l a z) (chartTensorField ob T.val z)
  rw [Finset.sum_apply,ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro l _
  let e := owner l
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  rw [show (returned l).field x = fundedOwnerField site part owner N T l ob z from
    congrFun (formula.field_eq src mapped l ob) z]
  have cov : part l x • (N l).readGlobalMeanTensor T p =
      part l x • integerFeedbackStressRead (N l).stress (fundedRoomPull D (chartTensorField ob T.val z)) := by
    by_cases off : part l x = 0
    · rw [off,zero_smul,zero_smul]
    have hit : x ∈ e.source := src l (subset_tsupport _ off)
    have back : e.symm p = x := e.left_inv hit
    have atObs : e.symm p ∈ ob.source := by rw [back]; exact ob.map_target hz
    have tensor : chartTensorField e T.val p = fundedRoomPull D (chartTensorField ob T.val z) := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      have same := quarticPacketComponent_chart_transition ob e (maximal a) (maximal (chart l))
        T.val p u v (e.map_source hit) atObs
      have here : ob (e.symm p) = z := by rw [back]; exact ob.right_inv hz
      change quarticPacketComponent e u v T.val p =
        quarticPacketComponent ob (D u) (D v) T.val (ob (e.symm p)) at same
      rw [here] at same
      exact same
    rw [(N l).readGlobalMeanTensor_eq_fixedStressRead T,Function.comp_apply,tensor]
  let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
  let J := (InnerProductSpace.toDual ℝ V).symm
  change (N l).frame p (J ((-1/2:ℝ) • (part l x • (N l).readGlobalMeanTensor T p).comp R)) =
    (N l).frame p (J ((-1/2:ℝ) • (part l x • integerFeedbackStressRead (N l).stress
      (fundedRoomPull D (chartTensorField ob T.val z))).comp R))
  rw [cov]

#print axioms fundedReturnOperator_apply

/-- A uniform frozen price from the given frame, inverse and fixed
reader. There is no cardinality or derivative of a partition in it. -/
theorem fundedReturnOperator_bound
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (B : ℝ)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (covered : ∀ l, (N l).support ⊆ site.obs (chart l))
    (stress : ∀ l, (N l).stress = j)
    (frame : ∀ l, ∀ p ∈ (N l).domain, ‖(N l).frame p‖ ≤ 1)
    (inverse : ∀ l, ∀ p ∈ (N l).domain,
      ‖metricRowRightInverse ((N l).metric p) ((N l).row p)‖ ≤ B)
    (a : idx) (z : X) (hz : z ∈ site.obs a) :
    ‖fundedReturnOperator site chart part N a z‖ ≤
      (1/2:ℝ)*B*‖integerFeedbackStressRead j‖*(fundedReturnOverlap site.atlas)^2 := by
  let ag := site.atlas
  let ob := site.chart a
  let x := ob.symm z
  let τ := fundedReturnOverlap ag
  let C := (1/2:ℝ)*B*‖integerFeedbackStressRead j‖*τ^2
  have tr := ag.integerPacketTransitionCost_spec ag.observationBody
    (fun i ↦ (ag.compact_observationBody i).isClosed) ag.observationBody_subset_source 0
  have view : x ∈ ag.observationBody a := by
    refine ⟨site.center a + (site.scale:ℝ) • z,?_,rfl⟩
    change z ∈ tsupport (nativeOuterCutoff (ag.cutoff a) (site.center a) site.scale) at hz
    rwa [nativeOuterCutoff_tsupport] at hz
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  have per (l : Room) : ‖fundedRoomMap site chart part N l a z‖ ≤ part l x * C := by
    let e := owner l
    let p := e x
    let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
    let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
    let J := (InnerProductSpace.toDual ℝ V).symm
    by_cases live : part l x = 0
    · have zero : fundedRoomMap site chart part N l a z = 0 := by
        apply ContinuousLinearMap.ext
        intro T
        change (N l).frame p (J ((-1/2:ℝ) • (part l x • integerFeedbackStressRead
          (N l).stress (fundedRoomPull D T)).comp R)) = 0
        simp [live]
      rw [zero,norm_zero,live,zero_mul]
    have hit : x ∈ tsupport (part l) := subset_tsupport _ live
    have supp : p ∈ (N l).support := by
      rw [mapped l]
      exact ⟨x,hit,rfl⟩
    have inside := (N l).buffered supp
    have obs := covered l supp
    have back : e.symm p = x := e.left_inv (src l hit)
    have same : e.symm p ∈ ag.observationBody a := by rw [back]; exact view
    have jac : ‖D‖ ≤ τ := by
      simpa only [norm_iteratedFDeriv_one,pow_one] using
        tr.2 site.center site.scale site.smallScale a (chart l) p obs same 1 le_rfl (by norm_num)
    have mask := part.nonneg l x
    have inv : ‖R‖ ≤ B := inverse l p inside
    have hB := (norm_nonneg _).trans inv
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg mask hC)
    intro T
    let φ := integerFeedbackStressRead j (fundedRoomPull D T)
    have read : ‖φ‖ ≤ ‖integerFeedbackStressRead j‖ * (τ^2 * ‖T‖) := by
      refine ((integerFeedbackStressRead j).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
        (norm_nonneg _))
      exact (fundedRoomPull_bound D T).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) jac 2) (norm_nonneg _))
    change ‖(N l).frame p (J ((-1/2:ℝ) • (part l x • integerFeedbackStressRead
      (N l).stress (fundedRoomPull D T)).comp R))‖ ≤ _
    rw [stress l]
    calc
      _ ≤ ‖(N l).frame p‖ * ‖J ((-1/2:ℝ) • (part l x • φ).comp R)‖ := ((N l).frame p).le_opNorm _
      _ ≤ 1 * ‖J ((-1/2:ℝ) • (part l x • φ).comp R)‖ :=
        mul_le_mul_of_nonneg_right (frame l p inside) (norm_nonneg _)
      _ = (1/2:ℝ) * ‖(part l x • φ).comp R‖ := by
        rw [one_mul,J.norm_map,norm_smul,show ‖(-1/2:ℝ)‖ = 1/2 by norm_num [Real.norm_eq_abs]]
      _ ≤ (1/2:ℝ) * (‖part l x • φ‖ * ‖R‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
      _ = (1/2:ℝ) * (part l x * ‖φ‖ * ‖R‖) := by rw [norm_smul,Real.norm_of_nonneg mask]
      _ ≤ (1/2:ℝ) * (part l x * (‖integerFeedbackStressRead j‖ * (τ^2*‖T‖)) * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left read mask) inv
          (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ∑ l, ‖fundedRoomMap site chart part N l a z‖ := norm_sum_le _ _
    _ ≤ ∑ l, part l x * C := Finset.sum_le_sum fun l _ ↦ per l
    _ = C := by rw [← Finset.sum_mul,one,one_mul]

#print axioms fundedReturnOperator_bound

/-- The operator field is smooth through mask boundaries. Outside a
support the whole room map has a zero germ. -/
theorem fundedReturnOperator_smooth
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target) :
    ContDiffAt ℝ ∞ (fundedReturnOperator site chart part N a) z := by
  let ob := site.chart a
  let x := ob.symm z
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  change ContDiffAt ℝ ∞ (fun y ↦ ∑ l, fundedRoomMap site chart part N l a y) z
  apply ContDiffAt.sum
  intro l _
  let e := owner l
  let back := (e : M → X) ∘ (ob.symm : X → M)
  let front := (ob : M → X) ∘ (e.symm : X → M)
  by_cases active : x ∈ tsupport (part l)
  · let both := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
    let U := both ∩ back ⁻¹' (N l).domain
    let O := e.target ∩ (e.symm : X → M) ⁻¹' ob.source
    have enter : back z ∈ (N l).domain := (N l).buffered (by
      rw [mapped l]
      exact ⟨x,active,rfl⟩)
    have atU : z ∈ U := ⟨⟨hz,src l active⟩,enter⟩
    have op : IsOpen both := ob.isOpen_inter_preimage_symm e.open_source
    have opO : IsOpen O := e.isOpen_inter_preimage_symm ob.open_source
    have b : ContDiffOn ℝ ∞ back both := maximalTransition_contDiffOn (maximal (chart l)) (maximal a)
    have opU : IsOpen U := b.continuousOn.isOpen_inter_preimage op (N l).openDomain
    have reg : ContDiffOn ℝ ∞ back U := b.mono inter_subset_left
    have land : MapsTo back U (N l).domain := fun _ hy ↦ hy.2
    have dualLand : MapsTo back U O := by
      intro y hy
      refine ⟨e.map_source hy.1.2,?_⟩
      change e.symm (e (ob.symm y)) ∈ ob.source
      rw [e.left_inv hy.1.2]
      exact ob.map_target hy.1.1
    have tr : ContDiffOn ℝ ∞ front O := maximalTransition_contDiffOn (maximal a) (maximal (chart l))
    let D := (fderiv ℝ front) ∘ back
    have jac : ContDiffOn ℝ ∞ D U :=
      (tr.fderiv_of_isOpen opO (m:=∞) (by simp)).comp reg dualLand
    have pull : ContDiffOn ℝ ∞ (fun y ↦ fundedRoomPull (D y)) U := by
      let L := ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X)
      have left := L.contDiff.comp_contDiffOn
        ((ContinuousLinearMap.compL ℝ X X ℝ).flip.contDiff.comp_contDiffOn jac)
      have right := (ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip.contDiff.comp_contDiffOn jac
      exact left.clm_comp right
    have mask : ContDiffOn ℝ ∞ (fun y ↦ part l (ob.symm y)) U :=
      ((part l).contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (maximal a))).contDiffOn.mono (fun _ hy ↦ hy.1.1)
    have read := (contDiffOn_const (c:=integerFeedbackStressRead (N l).stress)).clm_comp pull
    let R := fun p ↦ metricRowRightInverse ((N l).metric p) ((N l).row p)
    have inv : ContDiffOn ℝ ∞ R (N l).domain :=
      (contMDiffOn_metricRowRightInverse (N l).metric (N l).row (N l).metricSmooth.contMDiffOn
        (N l).rowSmooth.contMDiffOn (N l).positive (N l).onto).contDiffOn
    have post := (ContinuousLinearMap.compL ℝ V S ℝ).flip.contDiff.comp_contDiffOn
      (inv.comp reg land)
    let J := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have values := (contDiffOn_const (c:=J)).clm_comp
      ((post.clm_comp (mask.smul read)).const_smul (-1/2:ℝ))
    exact (((N l).frameSmooth.comp reg land).clm_comp values).contDiffAt (opU.mem_nhds atU)
  · have op : IsOpen (ob.target ∩ (ob.symm : X → M) ⁻¹' (tsupport (part l))ᶜ) :=
      ob.isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl
    apply (contDiffAt_const (c:=(0 : Form →L[ℝ] Y))).congr_of_eventuallyEq
    filter_upwards [op.mem_nhds (show z ∈ ob.target ∩
      (ob.symm : X → M) ⁻¹' (tsupport (part l))ᶜ from ⟨hz,active⟩)] with y hy
    have off : part l (ob.symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
    change fundedRoomMap site chart part N l a y = 0
    dsimp only [fundedRoomMap]
    simp [show part l ((site.chart a).symm y) = 0 from off]

#print axioms fundedReturnOperator_smooth

theorem fundedReturnOperator_germ {T : SymmetricTensorSection (I:=IM) (M:=M)}
    {returned : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner N T returned)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a) :
    let e := site.chart a
    let A := fundedReturnOperator site chart part N a
    let Q := finiteNormalMean Finset.univ returned
    ContDiffAt ℝ ∞ A z ∧
    Q.field ∘ (e.symm : X → M) =ᶠ[𝓝 z] (fun y ↦ A y (chartTensorField e T.val y)) := by
  intro e A Q
  have hit : z ∈ e.target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  refine ⟨fundedReturnOperator_smooth site chart part N src mapped a z hit,?_⟩
  filter_upwards [e.open_target.mem_nhds hit] with y hy
  exact fundedReturnOperator_apply site chart part N formula src mapped a y hy

#print axioms fundedReturnOperator_germ
/-- At every observer point the entire frozen operator is normal,
even on chart forms which need not arise from any global tensor. -/
theorem fundedReturnOperator_normal
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ (site.chart a).target) (b : Form) :
    fundedReturnOperator site chart part N a z b ∈
      firstJetNormal (fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z) := by
  let ob := site.chart a
  let x := ob.symm z
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have obs := Installation.chart_firstJetNormal_eq site.G ob (maximal a) z hz
    ((smooth x).mdifferentiableAt (by simp))
  rw [obs,fundedReturnOperator,ContinuousLinearMap.sum_apply]
  apply Submodule.sum_mem
  intro l _
  let e := owner l
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
  let J := (InnerProductSpace.toDual ℝ V).symm
  change (N l).frame p (J ((-1/2:ℝ) • (part l x • integerFeedbackStressRead
    (N l).stress (fundedRoomPull D b)).comp R)) ∈ _
  by_cases off : part l x = 0
  · simp [off]
  have live : x ∈ tsupport (part l) := subset_tsupport _ off
  have hp : p ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨x,live,rfl⟩)
  have back : e.symm p = x := e.left_inv (src l live)
  have own := Installation.chart_firstJetNormal_eq site.G e (maximal (chart l)) p ((N l).inside hp)
    ((smooth (e.symm p)).mdifferentiableAt (by simp))
  have range (t : V) : (N l).frame p t ∈ firstJetNormal (fderiv ℝ (site.G ∘ (e.symm : X → M)) p) :=
    (NormalMeanChart.fundedDivided site (chart l) (N l)).normal p hp t
  rw [own,back] at range
  exact range _

/-- Charge only the motion of the normal block. The tangent block
needs no inverse derivative, no mask derivative and no row derivative.
Take the geometry from PhysicalCorrectionOrderAt.funded_native_tangent_data. -/
theorem fundedReturnOperator_tangent
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a) {α L : ℝ} (ha : 0 < α)
    (geometry :
      let G := site.G ∘ ((site.chart a).symm : X → M)
      (∀ v, α * ‖v‖ ≤ ‖fderiv ℝ G z v‖) ∧ ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ L ∧
        DifferentiableAt ℝ (fderiv ℝ G) z) (b : Form) :
    let A := fundedReturnOperator site chart part N a
    let T := fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z
    let J := (fderiv ℝ A z).flip b
    ‖T.range.starProjection.comp J‖ ≤ L / α * ‖A z b‖ ∧
    ‖J‖^2 ≤ (L / α * ‖A z b‖)^2 + ‖(firstJetNormal T).starProjection.comp J‖^2 := by
  intro A T J
  have inside : z ∈ (site.chart a).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have da : DifferentiableAt ℝ A z :=
    (fundedReturnOperator_smooth site chart part N src mapped a z inside).differentiableAt (by simp)
  refine funded_frozen_tangent (site.G ∘ ((site.chart a).symm : X → M)) A z
    ha geometry.1 geometry.2.1 geometry.2.2 da ?_ b
  filter_upwards [(site.chart a).open_target.mem_nhds inside] with y hy
  exact fundedReturnOperator_normal site chart part N src mapped a y hy

#print axioms fundedReturnOperator_normal
#print axioms fundedReturnOperator_tangent

/-- For every derivative order the moving term in the return formula
has tangential price controlled only by lower jets of the actual total
field and positive jets of the immersion's first array. The top tensor
jet and all derivatives of the partition and inverse have disappeared. -/
theorem fundedReturnOperator_motion_jets {T : SymmetricTensorSection (I:=IM) (M:=M)}
    {returned : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner N T returned)
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (z : X) (hz : z ∈ site.obs a) {α : ℝ} (ha : 0 < α)
    (lower : ∀ v, α * ‖v‖ ≤ ‖fderiv ℝ (site.G ∘ ((site.chart a).symm : X → M)) z v‖)
    (k : ℕ) (regular : ContDiffAt ℝ k (chartTensorField (site.chart a) T.val) z) :
    let e := site.chart a
    let A := fundedReturnOperator site chart part N a
    let f := chartTensorField e T.val
    let B := fderiv ℝ (site.G ∘ (e.symm : X → M))
    let Q := finiteNormalMean Finset.univ returned
    let J := iteratedFDeriv ℝ k (fun y ↦ (A y - A z) (f y)) z
    let C := fundedTangentJetSum B (Q.field ∘ (e.symm : X → M)) z k / α
    ‖(B z).range.starProjection.compContinuousMultilinearMap J‖ ≤ C ∧
    ‖J‖^2 ≤ C^2 + ‖(firstJetNormal (B z)).starProjection.compContinuousMultilinearMap J‖^2 := by
  intro e A f B Q J C
  let Z := Q.field ∘ (e.symm : X → M)
  let R := fun y ↦ (A y - A z) (f y)
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
  have target : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
  have smoothG : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have regG : ContDiffOn ℝ ∞ (site.G ∘ (e.symm : X → M)) e.target :=
    (smoothG.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have db : ContDiffOn ℝ ∞ B e.target :=
    regG.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have dz : ContDiffOn ℝ ∞ Z e.target :=
    (Q.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  obtain ⟨smooth,germ⟩ := fundedReturnOperator_germ site chart part N formula src mapped a z hz
  have da : ContDiffAt ℝ k A z := smooth.of_le (by simp)
  have dr : ContDiffAt ℝ k R z := (da.sub (contDiffAt_const (c:=A z))).clm_apply regular
  refine funded_tangent_motion_jet B Z R e.open_target target db dz k dr ha lower ?_ ?_
  · filter_upwards [germ,e.open_target.mem_nhds target] with y hy hit
    change Z y = A y (f y) at hy
    rw [hy]
    exact fundedReturnOperator_normal site chart part N src mapped a y hit (f y)
  · filter_upwards [germ] with y hy
    change Z y = A y (f y) at hy
    change Z y - (A y - A z) (f y) ∈ _
    rw [hy,ContinuousLinearMap.sub_apply,sub_sub_cancel]
    exact fundedReturnOperator_normal site chart part N src mapped a z target (f y)

#print axioms fundedReturnOperator_motion_jets
end FundedFourthOperator
end CriticalEmbedding.Convergence
end
