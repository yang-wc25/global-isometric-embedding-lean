import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import CriticalEmbedding.Coefficients.NativeHeldKernelCharts
import CriticalEmbedding.SignedPencils.P03.NativeMasterRowIdentification

/-! # The genuine native held frames in registered stress coordinates

The paid kernel chart gives an ordered independent list spanning the
original held kernel. Its Euclidean coefficient map gives the actual
reference inclusion for the positive-scale frame continuation.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances


set_option backward.isDefEq.respectTransparency false

section Pivot

variable {S Z F X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two invertibilities distinguish the complete held kernel and the
chosen reference frame inside that kernel. -/
def heldFramePivot (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S) : Prop :=
  (L.prod B).IsInvertible ∧ (L.comp J).IsInvertible

def registeredHeldFrame (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S) : Z →L[ℝ] S :=
  (L.prod B).inverse.comp ((ContinuousLinearMap.inl ℝ Z F).comp (L.comp J))

private theorem heldFramePivot_coordinates (L : S →L[ℝ] Z) (B : S →L[ℝ] F)
    (J : Z →L[ℝ] S) (h : heldFramePivot L B J) (v : Z) :
    (L.prod B) (registeredHeldFrame L B J v) = (L (J v),0) := by
  exact h.1.self_apply_inverse (L (J v),0)

theorem registeredHeldFrame_range_inj (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (h : heldFramePivot L B J) :
    (registeredHeldFrame L B J).range=B.ker ∧ Function.Injective (registeredHeldFrame L B J) := by
  obtain ⟨e,he⟩ := h.1
  obtain ⟨g,hg⟩ := h.2
  have hA : Function.Injective (L.prod B) := by rw [← he]; exact e.injective
  have hG : Function.Bijective (L.comp J) := by rw [← hg]; exact g.bijective
  have hc := heldFramePivot_coordinates L B J h
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact congrArg Prod.snd (hc v)
  · intro w hw
    obtain ⟨v,hv⟩ := hG.2 (L w)
    refine ⟨v,hA ?_⟩
    rw [hc v]
    have hw₀ : B w = 0 := hw
    exact Prod.ext hv hw₀.symm
  · intro v w hvw
    apply hG.1
    exact congrArg Prod.fst ((hc v).symm.trans ((congrArg (L.prod B) hvw).trans (hc w)))

theorem registeredHeldFrame_eq_reference (L : S →L[ℝ] Z) (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (h : heldFramePivot L B J) (hJ : J.range≤B.ker) : registeredHeldFrame L B J=J := by
  obtain ⟨e,he⟩ := h.1
  have hA : Function.Injective (L.prod B) := by rw [← he]; exact e.injective
  ext v : 1
  apply hA
  rw [heldFramePivot_coordinates L B J h v]
  have hv : B (J v) = 0 := hJ ⟨v,rfl⟩
  exact Prod.ext rfl hv.symm

/-- Every onto held operator and genuine center frame determine a fixed
left coordinate of the required kind. -/
theorem exists_registered_held_frame_pivot (B : S →L[ℝ] F) (J : Z →L[ℝ] S)
    (hB : Function.Surjective B) (hJ : J.range=B.ker) (hi : Function.Injective J) :
    ∃ L : S →L[ℝ] Z, heldFramePivot L B J := by
  obtain ⟨l,hl⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := l.toContinuousLinearMap
  have hL (v : Z) : L (J v)=v := DFunLike.congr_fun hl v
  have hBJ (v : Z) : B (J v)=0 := hJ.le ⟨v,rfl⟩
  have hA : Function.Bijective (L.prod B) := by
    constructor
    · intro x y hxy
      have hb : B (x-y)=0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd hxy)
      obtain ⟨v,hv⟩ := hJ.ge (show x-y ∈ B.ker from hb)
      have hv₀ : v=0 := by
        rw [← hL v,hv,map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst hxy)
      exact sub_eq_zero.mp (hv.symm.trans (by rw [hv₀,map_zero]))
    · rintro ⟨z,w⟩
      obtain ⟨x,hx⟩ := hB w
      refine ⟨x+J (z-L x),Prod.ext ?_ ?_⟩
      · change L (x+J (z-L x))=z
        rw [map_add,hL]; abel
      · change B (x+J (z-L x))=w
        rw [map_add,hBJ,add_zero,hx]
  refine ⟨L,⟨(LinearEquiv.ofBijective (L.prod B).toLinearMap hA).toContinuousLinearEquiv,rfl⟩,?_⟩
  exact ⟨ContinuousLinearEquiv.refl ℝ Z,ContinuousLinearMap.ext (fun v => (hL v).symm)⟩

/-- The same readout works throughout a genuine open neighborhood of a
parameter value. Both the held operator and the reference columns can
vary smoothly with all the parameters. -/
theorem local_registered_held_frame (B : X → S →L[ℝ] F) (J : X → Z →L[ℝ] S)
    (O : Set X) (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hJ : ContDiffOn ℝ ∞ J O)
    (x₀ : X) (hx : x₀∈O) (hb : Function.Surjective (B x₀))
    (hr : (J x₀).range=(B x₀).ker) (hi : Function.Injective (J x₀)) :
    ∃ (U : Set X) (L : S →L[ℝ] Z), IsOpen U ∧ x₀∈U ∧ U⊆O ∧
      ContDiffOn ℝ ∞ (fun x => registeredHeldFrame L (B x) (J x)) U ∧
      ∀ x∈U, (registeredHeldFrame L (B x) (J x)).range=(B x).ker ∧
        Function.Injective (registeredHeldFrame L (B x) (J x)) ∧
        ((J x).range≤(B x).ker → registeredHeldFrame L (B x) (J x)=J x) := by
  obtain ⟨L,hbase⟩ := exists_registered_held_frame_pivot (B x₀) (J x₀) hb hr hi
  letI : CompleteSpace S := FiniteDimensional.complete ℝ S
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let T := fun x => L.prod (B x)
  let R := fun x => L.comp (J x)
  let pair : ((S →L[ℝ] Z) × (S →L[ℝ] F)) ≃L[ℝ] (S →L[ℝ] Z × F) :=
    ContinuousLinearMap.prodL (𝕜 := ℝ) ℝ
  have hT : ContDiffOn ℝ ∞ T O :=
    pair.contDiff.comp_contDiffOn ((contDiffOn_const (c := L)).prodMk hB)
  have hR : ContDiffOn ℝ ∞ R O := contDiffOn_const.clm_comp hJ
  let U := O∩{x | heldFramePivot L (B x) (J x)}
  have ho : IsOpen U := by
    have hT' := hT.continuousOn.isOpen_inter_preimage hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have hR' := hR.continuousOn.isOpen_inter_preimage hO ContinuousLinearMap.isOpen_setOfPred_isInvertible
    have eq : U = (O ∩ T ⁻¹' {A : S →L[ℝ] Z × F | A.IsInvertible}) ∩
        (O ∩ R ⁻¹' {A : Z →L[ℝ] Z | A.IsInvertible}) := by
      ext x
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    rw [eq]
    exact hT'.inter hR'
  refine ⟨U,L,ho,⟨hx,hbase⟩,inter_subset_left,?_,?_⟩
  · intro x hx
    have hstack : (T x).IsInvertible := hx.2.1
    have hInv : ContDiffAt ℝ ∞ (fun y => (T y).inverse) x :=
      hstack.contDiffAt_map_inverse.comp x ((hT x hx.1).contDiffAt (hO.mem_nhds hx.1))
    have hIn : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.inl ℝ Z F).comp (R y)) x :=
      contDiffAt_const.clm_comp ((hR x hx.1).contDiffAt (hO.mem_nhds hx.1))
    exact (hInv.clm_comp hIn).contDiffWithinAt
  · intro x hx
    have hf := registeredHeldFrame_range_inj L (B x) (J x) hx.2
    exact ⟨hf.1,hf.2,registeredHeldFrame_eq_reference L (B x) (J x) hx.2⟩

private theorem held_scale_cutoff (r : ℝ) (hr : 0<r) :
    ∃ (η : ℝ) (clock : ℝ → ℝ), 0<η ∧ ContDiff ℝ ∞ clock ∧
      (∀ t, |clock t|<r) ∧ ∀ t, |t|≤η → clock t=t := by
  let cutoff : ContDiffBump (0 : ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨r/4,fun t => cutoff t*t,by positivity,cutoff.contDiff.mul contDiff_id,?_,?_⟩
  · intro t
    by_cases ht : |t|<r/2
    · rw [abs_mul,abs_of_nonneg cutoff.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) cutoff.le_one).trans_lt (ht.trans (half_lt_self hr))
    · have hz : cutoff t=0 := cutoff.zero_of_le_dist (by
        change r/2≤dist t 0
        simpa only [Real.dist_eq,sub_zero] using le_of_not_gt ht)
      simpa only [hz,zero_mul,abs_zero] using hr
  · intro t ht
    have h : cutoff t=1 := cutoff.one_of_mem_closedBall (by
      change dist t 0≤r/4
      simpa only [Real.dist_eq,sub_zero] using ht)
    rw [h,one_mul]

/-- The frame is smooth on the full cylinder used by the registered
election. Throughout a positive collar it spans exactly the physical
held kernel. On every zero-scale slice where the reference columns are
already held, the new frame returns those very columns. -/
theorem registered_held_frame_scale_chart (B : ℝ × X → S →L[ℝ] F) (J : ℝ × X → Z →L[ℝ] S)
    (O : Set (ℝ × X)) (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hJ : ContDiffOn ℝ ∞ J O)
    (x₀ : X) (hx : ((0 : ℝ),x₀)∈O) (hb : Function.Surjective (B (0,x₀)))
    (hr : (J (0,x₀)).range=(B (0,x₀)).ker) (hi : Function.Injective (J (0,x₀))) :
    ∃ (U : Set X) (η : ℝ) (frame : ℝ × X → Z →L[ℝ] S), IsOpen U ∧ x₀∈U ∧ 0<η ∧
      ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ U) ∧
      ∀ t : ℝ, |t|≤η → ∀ x∈U, (t,x)∈O ∧ (frame (t,x)).range=(B (t,x)).ker ∧
        Function.Injective (frame (t,x)) ∧ ((J (t,x)).range≤(B (t,x)).ker → frame (t,x)=J (t,x)) := by
  obtain ⟨D,L,hD,h₀,hDO,hF,hchart⟩ := local_registered_held_frame B J O hO hB hJ (0,x₀) hx hb hr hi
  obtain ⟨r,hr₀,hball⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds h₀)
  obtain ⟨η,clock,hη,hclock,hclockr,hid⟩ := held_scale_cutoff r hr₀
  let U := Metric.ball x₀ r
  let pull : ℝ × X → ℝ × X := fun w => (clock w.1,w.2)
  have hmem (w : ℝ × X) (hw : w.2∈U) : pull w∈D := by
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (by simpa only [pull,Real.dist_eq,sub_zero] using hclockr w.1) (Metric.mem_ball.mp hw)
  refine ⟨U,η,fun w => registeredHeldFrame L (B (pull w)) (J (pull w)),
    Metric.isOpen_ball,Metric.mem_ball_self hr₀,hη,?_,?_⟩
  · exact hF.comp (((hclock.comp contDiff_fst).prodMk contDiff_snd).contDiffOn) (fun w hw => hmem w hw.2)
  · intro t ht x hxU
    have hp : pull (t,x)=(t,x) := Prod.ext (hid t ht) rfl
    have hd : (t,x)∈D := by rw [← hp]; exact hmem (t,x) hxU
    rw [hp]
    exact ⟨hDO hd,hchart (t,x) hd⟩

end Pivot

section Coordinates

variable {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℝ V]

def measuredVectorFrame {k : ℕ} (v : Fin k → V) : EuclideanSpace ℝ (Fin k) →L[ℝ] V :=
  (Fintype.linearCombination ℝ v).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toContinuousLinearMap

theorem measuredVectorFrame_smooth {k : ℕ} (v : Fin k → T → V) (U : Set T)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) U) : ContDiffOn ℝ ∞ (fun x => measuredVectorFrame (fun i => v i x)) U := by
  have e (x : T) : measuredVectorFrame (fun i => v i x) =
      ∑ i, (EuclideanSpace.proj i).smulRight (v i x) := by
    ext t : 1
    rw [ContinuousLinearMap.sum_apply]
    rfl
  simp_rw [e]
  apply ContDiffOn.sum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin k)) V
    (EuclideanSpace.proj i)).contDiff.comp_contDiffOn (hv i)

theorem measuredVectorFrame_span_inj {k : ℕ} (v : Fin k → V) (hi : LinearIndependent ℝ v) :
    (measuredVectorFrame v).range=Submodule.span ℝ (Set.range v) ∧ Function.Injective (measuredVectorFrame v) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  let F := Fintype.linearCombination ℝ v
  have hr : (measuredVectorFrame v).range=F.range := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm x,congrArg F (e.apply_symm_apply x)⟩
  exact ⟨hr.trans (Fintype.range_linearCombination ℝ v),
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi).comp e.injective⟩

end Coordinates

set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance nrhf_inst1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance nrhf_inst2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

private local instance nrhfTangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance nrhfTangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
private local instance nrhfTangentFinDim (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance nrhf_inst3 (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance nrhf_inst4 (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance nrhf_inst5 (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance nrhf_inst6 : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance nrhf_inst7 (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance nrhf_inst8 (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable (D : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin (D.beforePulse+1))

/-- On the original window, the registered stress-coordinate frame and
the actual held-coordinate matrix are obtained from the same native
center and pulse/angle lift. The positivity threshold is chosen before
the material points. -/
theorem native_window_registered_held_frames (sf : OldLine n → M → ℝ)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi : ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η>0, ∀ ε∈Ioc 0 η, ∀ (center x : M) (hx : x∈(extChartAt I center).source)
      (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Marks := (extChartAt I center x,v,s.val)
      let native := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε
      let stress := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)
      let H := fun z : Marks => (native z).comp stress.symm.toContinuousLinearMap
      ∃ U : Set Marks, IsOpen U ∧ y∈U ∧ ∃ Jref : Marks → Slots →L[ℝ] RawStress,
        ContDiffOn ℝ ∞ Jref U ∧ ∀ a∈U, (Jref a).range=(H a).ker ∧
          Function.Injective (Jref a) ∧ Function.Surjective (H a) := by
  obtain ⟨η,hη,he⟩ := NativeExactHeldWindow.kernel_charts b D raw z m ρ θ d ds δ C code
    sf metric lo hi hraw hd win
  refine ⟨η,hη,?_⟩
  intro ε hε center x hx v s y native stress H
  obtain ⟨charts,frames⟩ := he ε hε
  obtain ⟨W,hW,hyW,_,R,_,hR,_,_,_⟩ := charts center x hx v s
  obtain ⟨U,hU,hyU,_,f,hf,hspan⟩ := frames center x hx v s
  let J := fun a : Marks => stress.toContinuousLinearMap.comp (measuredVectorFrame (fun i => f i a))
  refine ⟨U∩W,hU.inter hW,⟨hyU,hyW⟩,J,contDiffOn_const.clm_comp
    ((measuredVectorFrame_smooth f U hf).mono inter_subset_left),?_⟩
  intro a ha
  obtain ⟨hi,hgen⟩ := hspan a ha.1
  obtain ⟨hs,hj⟩ := measuredVectorFrame_span_inj (fun i => f i a) hi
  have hkernel := hs.trans hgen
  refine ⟨le_antisymm ?_ ?_,stress.injective.comp hj,?_⟩
  · rintro _ ⟨v,rfl⟩
    have hzero : native a (measuredVectorFrame (fun i => f i a) v)=0 := hkernel.le ⟨v,rfl⟩
    change native a (stress.symm (stress (measuredVectorFrame (fun i => f i a) v)))=0
    simpa only [stress.symm_apply_apply] using hzero
  · intro Q hQ
    have hq : stress.symm Q∈(native a).ker := hQ
    obtain ⟨v,hv⟩ := hkernel.ge hq
    exact ⟨v,(congrArg stress hv).trans (stress.apply_symm_apply Q)⟩
  · intro target
    refine ⟨stress (R a target),?_⟩
    change native a (stress.symm (stress (R a target)))=target
    rw [stress.symm_apply_apply]
    exact DFunLike.congr_fun (hR a ha.2) target

/-- Identify the model kernel with the kernel of the actual measured
table in any tangent basis. The change of source uses the native stress
trivialization and the genuine symmetric-square coefficient equivalence,
in addition to the choice of Euclidean coordinates. -/
theorem native_chart_kernel_iff_measured {lo hi : ℝ} (ε : ℝ)
    (charts : NativeHeldChartsOn b D raw z m ρ θ d ds δ C code ε lo hi)
    (center x : M) (hx : x∈(extChartAt I center).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi)
    (tangent : Basis (Fin n) ℝ (TangentSpace I x))
    (order : Fin (verticalSlotCount n) ≃ Fin (D.beforePulse+1)) :
    let y : Marks := (extChartAt I center x,v,s.val)
    let a : PaidMark n M lo hi := (x,(fun i => (v i : Real.Angle)),s)
    let ξ := (originalStressFrame (I := I) b center x hx).toLinearEquiv.trans
      (physicalStressCoordinates tangent (stressFiberEquiv I M x))
    ∀ w : Native, w∈(nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε y).ker ↔
      ξ w∈(nativeMeasuredTable D raw z m ρ θ d ds (lo := lo) (hi := hi) δ C code ε a tangent order).ker := by
  intro y a ξ w
  obtain ⟨_,_,_,_,_,_,_,_,_,hker⟩ := charts center x hx v s
  let H := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε y
  let e := originalStressFrame (I := I) b center x hx
  let B := (originalIntegerHeld D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε a).toLinearMap
  have hmap : H.ker.map e.toLinearEquiv.toLinearMap=B.ker := hker
  have hw : w∈H.ker ↔ e w∈B.ker := by
    rw [← hmap]
    constructor
    · intro h; exact ⟨w,h,rfl⟩
    · rintro ⟨w',hw',h⟩
      have eq : w' = w := e.injective h
      exact eq ▸ hw'
  let c := physicalStressCoordinates tangent (stressFiberEquiv I M x)
  change w∈H.ker ↔ reindexedPhysicalHeld order B (c.symm (c (e w)))=0
  rw [c.symm_apply_apply,reindexedPhysicalHeld_eq_zero_iff]
  exact hw

/-- Keep the same native positive-coupling interval. A smooth moving held
table may depend on the scale, the material mark and the second reading.
At each true center its agreement with the measured native table supplies
both the frame and the epimorphism needed for positive-scale continuation. -/
theorem native_registered_positive_scale_frames {Reading : Type*}
    [NormedAddCommGroup Reading] [NormedSpace ℝ Reading]
    (sf : OldLine n → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (lo hi : ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ t, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d t))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ η>0, ∀ ε∈Ioc 0 η, ∀ (center x : M) (hx : x∈(extChartAt I center).source)
      (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      let y : Marks := (extChartAt I center x,v,s.val)
      let native := nativeIntegerHeldChart (I := I) b center D raw z m ρ θ d ds δ C code ε
      let stress := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin ((n+1).choose 2) => ℝ)
      let H := fun z : Marks => (native z).comp stress.symm.toContinuousLinearMap
      ∃ U : Set Marks, IsOpen U ∧ y∈U ∧ ∃ Jref : Marks → Slots →L[ℝ] RawStress,
        ContDiffOn ℝ ∞ Jref U ∧ (∀ a∈U, (Jref a).range=(H a).ker ∧ Function.Injective (Jref a)) ∧
        ∀ (second : Reading) (O : Set (ℝ × (Marks × Reading))) (B : ℝ × (Marks × Reading) → RawStress →L[ℝ] HeldRows),
          IsOpen O → ((0 : ℝ),y,second)∈O → ContDiffOn ℝ ∞ B O → B (0,y,second)=H y →
          ∃ (W : Set (Marks × Reading)) (κ : ℝ) (frame : ℝ × (Marks × Reading) → Slots →L[ℝ] RawStress),
            IsOpen W ∧ (y,second)∈W ∧ 0<κ ∧ ContDiffOn ℝ ∞ frame ((univ : Set ℝ) ×ˢ W) ∧
            ∀ t : ℝ, |t|≤κ → ∀ z∈W, (t,z)∈O ∧ z.1∈U ∧ (frame (t,z)).range=(B (t,z)).ker ∧
              Function.Injective (frame (t,z)) ∧ (B (t,z)=H z.1 → frame (t,z)=Jref z.1) := by
  obtain ⟨η,hη,hcharts⟩ := native_window_registered_held_frames D raw z b m ρ θ d ds δ C code
    sf metric lo hi hraw hd win
  refine ⟨η,hη,?_⟩
  intro ε hε center x hx v s y native stress H
  obtain ⟨U,hU,hy,Jref,hJ,hchart⟩ := hcharts ε hε center x hx v s
  refine ⟨U,hU,hy,Jref,hJ,fun a ha => ⟨(hchart a ha).1,(hchart a ha).2.1⟩,?_⟩
  intro second O B hO hc hB hsame
  let readMark := fun w : ℝ × (Marks × Reading) => w.2.1
  let O' := O∩readMark ⁻¹' U
  have hop : IsOpen O' := hO.inter (hU.preimage (continuous_fst.comp continuous_snd))
  have hJ' : ContDiffOn ℝ ∞ (fun w => Jref (readMark w)) O' :=
    hJ.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun w hw => hw.2)
  have hseed := hchart y hy
  obtain ⟨W,κ,frame,hW,hyW,hκ,hframe,ht⟩ := registered_held_frame_scale_chart B
    (fun w => Jref (readMark w)) O' hop (hB.mono inter_subset_left) hJ' (y,second) ⟨hc,hy⟩
    (by rw [hsame]; exact hseed.2.2) (by rw [hsame]; exact hseed.1) hseed.2.1
  refine ⟨W,κ,frame,hW,hyW,hκ,hframe,?_⟩
  intro t htκ w hw
  obtain ⟨hwO,hr,hi,hback⟩ := ht t htκ w hw
  refine ⟨hwO.1,hwO.2,hr,hi,?_⟩
  intro hBW
  apply hback
  rw [hBW]
  exact (hchart w.1 hwO.2).1.le

end Actual

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_window_registered_held_frames

#print axioms CriticalEmbedding.SignedPencils.P03.native_chart_kernel_iff_measured
#print axioms CriticalEmbedding.SignedPencils.P03.native_registered_positive_scale_frames
