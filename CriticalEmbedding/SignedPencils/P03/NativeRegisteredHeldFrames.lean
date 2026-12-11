import CriticalEmbedding.SignedPencils.P03.RegisteredHeldFramePivot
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
