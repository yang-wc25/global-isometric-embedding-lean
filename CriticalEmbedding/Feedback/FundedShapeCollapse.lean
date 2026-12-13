import CriticalEmbedding.Feedback.FundedFourthOperator
import CriticalEmbedding.Feedback.FundedLocalReading
import CriticalEmbedding.Feedback.FundedSumNormal

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Installation.FirstJetClass Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths CriticalEmbedding.Phase1
open CriticalEmbedding.NewBatch09 Installation.PolarGap Installation.NativeAccelerationJets
open scoped BigOperators ContDiff Topology NNReal Classical InnerProductSpace

section FundedShapeCollapse
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 210000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedCollapseFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedCollapseFormSpace (n : ℕ) :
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
local notation "RoomTensor" => SymmetricTensorSection (I:=IM) (M:=M)

section Shape
variable {F : M → Y} {e d : OpenPartialHomeomorph M X} {σ : ℝ}

/-- A genuine shape covector expressed in the observer's two slots. -/
def fundedShapeImage (C : NormalMeanChart S q F d σ) (z : X) (b : V) : Form :=
  normalMeanStressReader C.stress ((-2:ℝ) • (InnerProductSpace.toDual ℝ V b).comp (C.row z))

def fundedSolveCoordinates (N : NormalMeanChart S q F e σ) (p : X)
    (φ : StrongDual ℝ S) : V :=
  (InnerProductSpace.toDual ℝ V).symm
    ((-1/2:ℝ) • metricRowCoefficient (N.metric p) (N.row p) φ)

/-- Realized strains have the same physical response in any owner.
The two stress coordinates, the positive metrics, and the two frames
may all differ. Only the receiving frame needs full normal range. -/
theorem funded_owner_shape_response
    (C : NormalMeanChart S q F d σ) (N : NormalMeanChart S q F e σ)
    (hd : d ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (dim : q+n = criticalDim n) {p : X} (hp : p ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) p))
    (src : e.symm p ∈ d.source) (hc : d (e.symm p) ∈ C.domain)
    (b : V) (φ : StrongDual ℝ S)
    (read : ∀ u v : X,
      let J := fderiv ℝ ((d : M → X) ∘ (e.symm : X → M)) p
      φ (N.stress.symm (symmetricSquareProduct X u v)) =
        fundedShapeImage C (d (e.symm p)) b (J u) (J v)) :
    (∀ w ∈ (N.row p).ker, φ w = 0) ∧
    N.frame p (fundedSolveCoordinates N p φ) = C.frame (d (e.symm p)) b := by
  let C₀ : NormalMeanChart S q F d σ := { C with
    forcing := fun _ ↦ 0
    forcingSmooth := contDiffOn_const
    vanishes := fun _ _ _ ↦ rfl }
  let P : QuarticMeanField n M := ⟨fun _ ↦ 0,contMDiff_const⟩
  have eq (y : X) (_ : y ∈ C₀.domain) :
      P.field ∘ (d.symm : X → M) =ᶠ[𝓝 y] C₀.position := by
    filter_upwards with u
    simp [P,C₀,NormalMeanChart.position,NormalMeanChart.coefficient,metricRowCoefficient]
  obtain ⟨D,O,_,mem,inside,stress,frame,_,_,row,_⟩ :=
    C₀.exists_observer_active_reading hd he smooth P eq (fun _ _ _ _ ↦ rfl)
      p (N.inside hp) src hc
  have dp := inside mem
  have span : D.frame p b ∈ (N.frame p).range := by
    rw [N.funded_frame_range hp dim imm]
    exact D.normal p dp b
  obtain ⟨c,coord⟩ := span
  change N.frame p c = D.frame p b at coord
  let dual := InnerProductSpace.toDual ℝ V
  have factor : φ = (-2:ℝ) • (dual c).comp (N.row p) := by
    apply N.nativeSlotMap_injective
    funext i
    let u := nativeSlotBasis n i.1
    let v := nativeSlotBasis n i.2
    let R := (d : M → X) ∘ (e.symm : X → M)
    let J := fderiv ℝ R p
    have pure : D.row p (D.stress.symm (symmetricSquareProduct X u v)) =
        C.row (R p) (C.stress.symm (symmetricSquareProduct X (J u) (J v))) := by
      rw [stress]
      exact row p dp u v
    change φ (N.stress.symm (symmetricSquareProduct X u v)) =
      -2 * inner ℝ c (N.row p (N.stress.symm (symmetricSquareProduct X u v)))
    rw [read u v]
    change -2 * inner ℝ b (C.row (R p)
      (C.stress.symm (symmetricSquareProduct X (J u) (J v)))) = _
    rw [← pure,D.shape p dp u v,N.shape p hp u v]
    simp only [real_inner_smul_right,(N.frame p).adjoint_inner_right,
      (D.frame p).adjoint_inner_right,coord]
  constructor
  · intro w hw
    rw [factor]
    change -2 * inner ℝ c (N.row p w) = 0
    rw [show N.row p w = 0 from hw,inner_zero_right,mul_zero]
  have recovery : metricRowCoefficient (N.metric p) (N.row p) φ = (-2:ℝ) • dual c := by
    apply ContinuousLinearMap.ext
    intro w
    rw [factor]
    change -2 * dual c (N.row p (metricRowRightInverse (N.metric p) (N.row p) w)) =
      -2 * dual c w
    rw [metricRowRightInverse_rightInverse (N.metric p) (N.positive p hp) (N.row p) (N.onto p hp) w]
  unfold fundedSolveCoordinates
  rw [recovery,smul_smul,show (-1/2:ℝ)*(-2) = 1 by norm_num,one_smul]
  change N.frame p (dual.symm (dual c)) = _
  rw [dual.symm_apply_apply,coord,frame] <;> rfl

/-- The defect is measured in one chart before inserting any partition. -/
def fundedShapeDefect (C : NormalMeanChart S q F d σ) (z : X) (φ : StrongDual ℝ S) :
    StrongDual ℝ S :=
  φ - (metricRowCoefficient (C.metric z) (C.row z) φ).comp (C.row z)

theorem fundedShapeDefect_apply (C : NormalMeanChart S q F d σ) (z : X)
    (φ : StrongDual ℝ S) (w : S) :
    fundedShapeDefect C z φ w = φ (C.kernelPart z w) := by
  unfold NormalMeanChart.kernelPart
  rw [map_sub] <;> rfl

theorem fundedShapeDefect_zero (C : NormalMeanChart S q F d σ) {z : X} (hz : z ∈ C.domain)
    (φ : StrongDual ℝ S) (ann : ∀ w ∈ (C.row z).ker, φ w = 0) :
    fundedShapeDefect C z φ = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  rw [fundedShapeDefect_apply]
  exact ann (C.kernelPart z w) (C.kernelPart_mem hz w)

theorem fundedShapeImage_split (C : NormalMeanChart S q F d σ) (z : X)
    (φ : StrongDual ℝ S) :
    normalMeanStressReader C.stress φ =
      fundedShapeImage C z (fundedSolveCoordinates C z φ) +
      normalMeanStressReader C.stress (fundedShapeDefect C z φ) := by
  have sharp : InnerProductSpace.toDual ℝ V (fundedSolveCoordinates C z φ) =
      (-1/2:ℝ) • metricRowCoefficient (C.metric z) (C.row z) φ :=
    (InnerProductSpace.toDual ℝ V).apply_symm_apply _
  unfold fundedShapeImage
  rw [sharp,← map_add]
  apply congrArg (normalMeanStressReader C.stress)
  apply ContinuousLinearMap.ext
  intro w
  change φ w = -2 * (-1/2 * (metricRowCoefficient (C.metric z) (C.row z) φ (C.row z w))) +
    (φ w - metricRowCoefficient (C.metric z) (C.row z) φ (C.row z w))
  ring

theorem fundedShapeImage_tensor (C : NormalMeanChart S q F d σ) (z : X) (T : RoomTensor) :
    chartTensorField d T.val z = normalMeanStressReader C.stress (C.readGlobalMeanTensor T z) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact (C.readGlobalMeanTensor_slot T z u v).symm

/-- Compatibility in just the observer implies compatibility in every
active receiving room, and equality of the two unmasked positions. -/
theorem funded_owner_tensor_response
    (C : NormalMeanChart S q F d σ) (N : NormalMeanChart S q F e σ)
    (hd : d ∈ maximalAtlas IM ∞ M) (he : e ∈ maximalAtlas IM ∞ M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) 2 F)
    (dim : q+n = criticalDim n) {p : X} (hp : p ∈ N.domain)
    (imm : Injective (fderiv ℝ (F ∘ (e.symm : X → M)) p))
    (src : e.symm p ∈ d.source) (hc : d (e.symm p) ∈ C.domain)
    (T : RoomTensor)
    (ann : ∀ w ∈ (C.row (d (e.symm p))).ker, C.readGlobalMeanTensor T (d (e.symm p)) w = 0) :
    (∀ w ∈ (N.row p).ker, N.readGlobalMeanTensor T p w = 0) ∧
    N.frame p (fundedSolveCoordinates N p (N.readGlobalMeanTensor T p)) =
      C.frame (d (e.symm p)) (fundedSolveCoordinates C (d (e.symm p))
        (C.readGlobalMeanTensor T (d (e.symm p)))) := by
  apply funded_owner_shape_response C N hd he smooth dim hp imm src hc
  intro u v J
  have split := fundedShapeImage_split C (d (e.symm p)) (C.readGlobalMeanTensor T (d (e.symm p)))
  rw [fundedShapeDefect_zero C hc _ ann,map_zero,add_zero,← fundedShapeImage_tensor C _ T] at split
  rw [← split,N.readGlobalMeanTensor_slot]
  exact quarticPacketComponent_chart_transition d e hd he T.val p u v (N.inside hp) src

end Shape

variable (site : Site) (chart : Room → idx)
  (part : SmoothPartitionOfUnity Room IM M (univ : Set M))
  (N : ∀ l, NormalMeanChart S q site.reference (site.chart (chart l)) site.σ)
local notation "owner" => (fun l ↦ site.chart (chart l))

/-- On the image of one observer's shape the original, fully masked
operator inverts the physical shape exactly. Its individual right
inverses are unchanged. -/
theorem fundedReturnOperator_shape
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.G (site.chart a) site.slope)
    {z : X} (hz : z ∈ C.domain) (b : V) :
    fundedReturnOperator site chart part N a z (fundedShapeImage C z b) = C.frame z b := by
  let ob := site.chart a
  let x := ob.symm z
  let H := fundedShapeImage C z b
  have maximal (i : idx) : site.chart i ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun w : Y ↦ (site.scale:ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  have one : ∑ l, part l x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using part.sum_eq_one (Set.mem_univ x)
  have total : ∑ l, part l x • C.frame z b = C.frame z b := by
    rw [← Finset.sum_smul,one,one_smul]
  rw [fundedReturnOperator,ContinuousLinearMap.sum_apply]
  refine Eq.trans ?_ total
  refine Finset.sum_congr rfl ?_
  intro l _
  let e := owner l
  let p := e x
  let D := fderiv ℝ ((ob : M → X) ∘ (e.symm : X → M)) p
  let pull : Form →L[ℝ] Form :=
    ((ContinuousLinearMap.compL ℝ X (StrongDual ℝ X) (StrongDual ℝ X))
      ((ContinuousLinearMap.compL ℝ X X ℝ).flip D)).comp
        ((ContinuousLinearMap.compL ℝ X X (StrongDual ℝ X)).flip D)
  let φ := integerFeedbackStressRead (N l).stress (pull H)
  let R := metricRowRightInverse ((N l).metric p) ((N l).row p)
  let J := (InnerProductSpace.toDual ℝ V).symm
  change (N l).frame p (J ((-1/2:ℝ) • (part l x • φ).comp R)) = part l x • C.frame z b
  have mask : (part l x • φ).comp R = part l x • φ.comp R := rfl
  rw [mask,smul_comm (-1/2:ℝ) (part l x),map_smul,map_smul]
  by_cases off : part l x = 0
  · rw [off,zero_smul,zero_smul]
  apply congrArg (fun t : Y ↦ part l x • t)
  have live : x ∈ tsupport (part l) := subset_tsupport _ off
  have hp : p ∈ (N l).domain := (N l).buffered (by
    rw [mapped l]
    exact ⟨x,live,rfl⟩)
  have back : e.symm p = x := e.left_inv (src l live)
  have src' : e.symm p ∈ ob.source := by rw [back]; exact ob.map_target (C.inside hz)
  have atObs : ob (e.symm p) = z := by rw [back]; exact ob.right_inv (C.inside hz)
  have hc : ob (e.symm p) ∈ C.domain := by rw [atObs]; exact hz
  let L := NormalMeanChart.fundedDivided site (chart l) (N l)
  have inj := funded_divided_chart_injective site imm (chart l) p ((N l).inside hp)
  have slots (u v : X) : φ (L.stress.symm (symmetricSquareProduct X u v)) =
      fundedShapeImage C (ob (e.symm p)) b (D u) (D v) := by
    rw [atObs]
    change integerFeedbackStressRead (N l).stress (pull H)
      ((N l).stress.symm (symmetricSquareProduct X u v)) = H (D u) (D v)
    rw [integerFeedbackStressRead_product]
    let ψ := (-2:ℝ) • (InnerProductSpace.toDual ℝ V b).comp (C.row z)
    change (ψ (C.stress.symm (symmetricSquareProduct X (D u) (D v))) +
      ψ (C.stress.symm (symmetricSquareProduct X (D v) (D u)))) / 2 =
      ψ (C.stress.symm (symmetricSquareProduct X (D u) (D v)))
    rw [symmetricSquareProduct_comm X (D v) (D u)]
    ring
  have answer := (funded_owner_shape_response C L (maximal a) (maximal (chart l))
    (smooth.of_le (by simp)) dim hp inj src' hc b φ slots).2
  change L.frame p (fundedSolveCoordinates L p φ) = C.frame (ob (e.symm p)) b at answer
  rw [atObs] at answer
  exact answer

/-- For arbitrary input the only argument of the mixed operator left after
subtraction of a single observer solve is that observer's kernel defect. -/
theorem fundedReturnOperator_defect
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.G (site.chart a) site.slope)
    {z : X} (hz : z ∈ C.domain) (φ : StrongDual ℝ S) :
    let A := fundedReturnOperator site chart part N a z
    A (normalMeanStressReader C.stress φ) =
      C.frame z (fundedSolveCoordinates C z φ) +
        A (normalMeanStressReader C.stress (fundedShapeDefect C z φ)) := by
  intro A
  rw [fundedShapeImage_split C z φ,map_add]
  exact congrArg (fun w ↦ w + A (normalMeanStressReader C.stress (fundedShapeDefect C z φ)))
    (fundedReturnOperator_shape site chart part N dim imm src mapped a C hz _)

/-- All derivatives agree with a single unmasked solve on a compatible
germ. Only the observer kernel is tested, even at mask boundaries. -/
theorem fundedReturnOperator_compatible_jets
    (dim : q+n = criticalDim n)
    (imm : ∀ x : M, Injective (mfderiv IM 𝓘(ℝ,Y) site.reference x))
    (src : ∀ l, tsupport (part l) ⊆ (owner l).source)
    (mapped : ∀ l, (N l).support = owner l '' tsupport (part l))
    (a : idx) (C : NormalMeanChart S q site.G (site.chart a) site.slope)
    {z : X} (hz : z ∈ C.domain) {T : RoomTensor} {fields : Room → QuarticMeanField n M}
    (formula : FundedOwnerFormula site part owner N T fields)
    (ann : ∀ᶠ y in 𝓝 z, ∀ w ∈ (C.row y).ker, C.readGlobalMeanTensor T y w = 0)
    (k : ℕ) :
    iteratedFDeriv ℝ k ((finiteNormalMean Finset.univ fields).field ∘
      ((site.chart a).symm : X → M)) z =
      iteratedFDeriv ℝ k (fun y ↦ C.frame y
        (fundedSolveCoordinates C y (C.readGlobalMeanTensor T y))) z := by
  have same : (finiteNormalMean Finset.univ fields).field ∘
      ((site.chart a).symm : X → M) =ᶠ[𝓝 z]
      fun y ↦ C.frame y (fundedSolveCoordinates C y (C.readGlobalMeanTensor T y)) := by
    filter_upwards [C.openDomain.mem_nhds hz,ann] with y hy kill
    rw [Function.comp_apply,fundedReturnOperator_apply site chart part N formula src mapped a y
      (C.inside hy),fundedShapeImage_tensor C y T,
      fundedReturnOperator_defect site chart part N dim imm src mapped a C hy,
      fundedShapeDefect_zero C hy _ kill,map_zero,map_zero,add_zero]
  exact (same.iteratedFDeriv ℝ k).eq_of_nhds

#print axioms funded_owner_shape_response
#print axioms funded_owner_tensor_response
#print axioms fundedReturnOperator_shape
#print axioms fundedReturnOperator_defect
#print axioms fundedReturnOperator_compatible_jets
end FundedShapeCollapse
end CriticalEmbedding.Convergence
end
