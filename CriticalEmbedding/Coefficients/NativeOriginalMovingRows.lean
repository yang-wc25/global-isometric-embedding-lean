import CriticalEmbedding.Coefficients.NativeOriginalMovingOrdinary

/-! Continue the precise two right columns and the precise two left
stress columns of a reference angular curve. Both transported frames
agree with the prior functions on the complete reference time germ. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

section Rows
variable {X H E T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- For an actual left null vector the graph row is recovered from
its orthogonal projection onto the reference cokernel. -/
theorem original_cokernel_graph_recovers (B C : X →L[ℝ] H)
    (pivot : (rankQBlockA B C).IsInvertible) (l : H) (null : ∀ v,⟪l,C v⟫_ℝ=0) :
    schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l)=l := by
  apply (InnerProductSpace.toDual ℝ H).injective
  ext y
  let u := (rankQBlockA B C).inverse (B.range.orthogonalProjectionOnto y)
  let x := rankQRangeSection B u
  have perp : y - C x ∈ B.rangeᗮ := by
    apply B.range.orthogonalProjectionOnto_eq_zero_iff.mp
    rw [map_sub]
    change B.range.orthogonalProjectionOnto y - rankQBlockA B C u = 0
    exact sub_eq_zero.mpr (pivot.self_apply_inverse _).symm
  have proj : (schurCokernelProjection B C y : H) = y - C x := by
    have h : schurCokernelProjection B C y = B.rangeᗮ.orthogonalProjectionOnto (y - C x) := by
      rw [map_sub]
      rfl
    rw [h]
    exact congrArg Subtype.val
      (B.rangeᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y - C x,perp⟩)
  change ⟪schurCokernelGraph B C (B.rangeᗮ.orthogonalProjectionOnto l),y⟫_ℝ = ⟪l,y⟫_ℝ
  rw [schurCokernelGraph_inner,B.rangeᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right,
    proj,inner_sub_right,null,sub_zero]

/-- Equal Schur residuals transfer both row equations and reproduce
the precise old row on its own slice, for any common pivot. -/
theorem original_schur_pair_transport (B C C' : X →L[ℝ] H)
    (old : (rankQBlockA B C).IsInvertible) (fresh : (rankQBlockA B C').IsInvertible)
    (same : rankQSchur B C'=rankQSchur B C) (r : X) (l : H)
    (right : C r=0) (left : ∀ v,⟪l,C v⟫_ℝ=0) :
    let kr := rankQKernelProjection B r
    let kl := B.rangeᗮ.orthogonalProjectionOnto l
    rankQKernelGraph B C kr=r ∧ schurCokernelGraph B C kl=l ∧
      C' (rankQKernelGraph B C' kr)=0 ∧ ∀ v,⟪schurCokernelGraph B C' kl,C' v⟫_ℝ=0 := by
  intro kr kl
  have rr := rankQKernelGraph_projection_of_mem_ker B C old r right
  have ll := original_cokernel_graph_recovers B C old l left
  refine ⟨rr,ll,?_,?_⟩
  · apply (rankQKernelGraph_mem_ker_iff B C' fresh kr).mpr
    rw [same]
    apply (rankQKernelGraph_mem_ker_iff B C old kr).mp
    change C (rankQKernelGraph B C (rankQKernelProjection B r))=0
    rwa [rr]
  · intro v
    calc
      _ = ⟪kl,rankQSchur B C' (rankQKernelProjection B v)⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C' fresh]
      _ = ⟪kl,rankQSchur B C (rankQKernelProjection B v)⟫_ℝ := by rw [same]
      _ = ⟪schurCokernelGraph B C kl,C v⟫_ℝ := by
        rw [schurCokernelGraph_inner,schurCokernelProjection_apply_pencil B C old]
      _ = 0 := by rw [ll]; exact left v

/-- Start with the two entire reference functions along time. The
material and angular variations enter the same smooth graph. Smooth
input curves may have any number of reference time parameters. -/
theorem transport_original_ordinary_rows (A : E → X →L[ℝ] X →L[ℝ] H)
    (U : Set E) (opened : IsOpen U) (z₀ : E) (inU : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL)))
    (time : T) (displ : T → K) (r : T → Fin 2 → X) (l : T → Fin 2 → H) (atTime : displ time=0)
    (curve : ∀ᶠ t in 𝓝 time,ContDiffAt ℝ ∞ displ t ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A z₀ (ξ+(displ t:X)) (r t i)=0) ∧
      ∀ i v,⟪l t i,A z₀ (ξ+(displ t:X)) v⟫_ℝ=0) :
    ∃ (δ : E×T → K) (right : E×T → Fin 2 → X) (left : E×T → Fin 2 → H),
      (∀ᶠ t in 𝓝 time,δ (z₀,t)=displ t ∧ right (z₀,t)=r t ∧ left (z₀,t)=l t) ∧
      ∀ᶠ z in 𝓝 (z₀,time),
        let B := A z.1 (ξ+(δ z:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ δ z ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => right w i) z) ∧
          (∀ i,ContDiffAt ℝ ∞ (fun w => left w i) z) ∧
          (∀ i,B (right z i)=0) ∧ (∀ i v,⟪left z i,B v⟫_ℝ=0) ∧
          finrank ℝ B.ker=finrank ℝ (A z₀ (ξ+(displ z.2:X))).ker := by
  let B := A z₀ ξ
  obtain ⟨θ,fix,«near»⟩ := original_moving_schur_chart A U opened z₀ inU smooth ξ K onto
  let argument (z : E×T) := (z.1,displ z.2)
  let δ (z : E×T) := θ (argument z)
  let C (z : E×T) := A z.1 (ξ+(δ z:X))
  let C₀ (t : T) := A z₀ (ξ+(displ t:X))
  let right (z : E×T) (i : Fin 2) := rankQKernelGraph B (C z) (rankQKernelProjection B (r z.2 i))
  let left (z : E×T) (i : Fin 2) := schurCokernelGraph B (C z) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
  have src : Tendsto argument (𝓝 (z₀,time)) (𝓝 (z₀,(0:K))) := by
    simpa only [argument,atTime] using
      (continuousAt_fst.prodMk (curve.self_of_nhds.1.continuousAt.comp
        (continuousAt_snd : ContinuousAt Prod.snd (z₀,time)))).tendsto
  have hlocal := src.eventually «near»
  have hcurve := (continuous_snd.tendsto (z₀,time)).eventually curve
  have hdata : ∀ᶠ z : (E×T) in 𝓝 (z₀,time),
      ∀ i,rankQKernelGraph B (C₀ z.2) (rankQKernelProjection B (r z.2 i))=r z.2 i ∧
        schurCokernelGraph B (C₀ z.2) (B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))=l z.2 i ∧
        C z (right z i)=0 ∧ ∀ v,⟪left z i,C z v⟫_ℝ=0 := by
    filter_upwards [hlocal,hcurve] with z hz hc
    have row (i : Fin 2) := original_schur_pair_transport B (C₀ z.2) (C z)
      hz.2.2.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.1 (r z.2 i) (l z.2 i) (hc.2.2.2.1 i) (hc.2.2.2.2 i)
    exact row
  refine ⟨δ,right,left,?_,?_⟩
  · have line := (continuous_const.prodMk continuous_id :
        Continuous (fun t : T => (z₀,t))).continuousAt (x := time)
    have fixed : ∀ᶠ t in 𝓝 time,θ (z₀,displ t)=displ t := by
      exact curve.self_of_nhds.1.continuousAt.tendsto.eventually
        (show ∀ᶠ a in 𝓝 (displ time),θ (z₀,a)=a from atTime.symm ▸ fix)
    filter_upwards [fixed,line.tendsto.eventually hdata] with t ht rows
    have eq : C (z₀,t)=C₀ t := congrArg (fun a : K => A z₀ (ξ+(a:X))) ht
    refine ⟨ht,funext (fun i => ?_),funext (fun i => ?_)⟩
    · change rankQKernelGraph B (C (z₀,t)) _=r t i
      rw [eq]
      exact (rows i).1
    · change schurCokernelGraph B (C (z₀,t)) _=l t i
      rw [eq]
      exact (rows i).2.1
  · filter_upwards [hlocal,hcurve,hdata] with z hz hc rows
    have sd : ContDiffAt ℝ ∞ δ z := hz.2.1.comp z
      (contDiffAt_fst.prodMk (hc.1.comp z contDiffAt_snd))
    have sc : ContDiffAt ℝ ∞ C z := ((smooth.contDiffAt (opened.mem_nhds hz.1)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z sd))
    have lifts (i : Fin 2) := schur_lifted_pair_smooth B C
      (fun z : E×T => B.rangeᗮ.orthogonalProjectionOnto (l z.2 i))
      (fun z : E×T => rankQKernelProjection B (r z.2 i)) z sc
      (B.rangeᗮ.orthogonalProjectionOnto.contDiff.contDiffAt.comp z ((hc.2.2.1 i).comp z contDiffAt_snd))
      ((rankQKernelProjection B).contDiff.contDiffAt.comp z ((hc.2.1 i).comp z contDiffAt_snd)) hz.2.2.2.1
    exact ⟨hz.1,sd,fun i => (lifts i).1,fun i => (lifts i).2,fun i => (rows i).2.2.1,
      fun i => (rows i).2.2.2,hz.2.2.2.2.2.2⟩

end Rows

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.«pi») := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.«pi»))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.intrinsicStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "MarkForms" c:arg => Forms b P (MarkAt (c).1 (c).2)
local notation:max "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Joint functions of the real sphere parameter, material mark and
reference time. The same left coefficients are read through the
original moving stress kernel isomorphism. -/
def MaterialKernelPatch.originalMovingRows
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (time : T) (ξ : T → Cov) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm) : Prop :=
  ∃ (angle : ChartParam×T → Cov) (right : ChartParam×T → Fin 2 → Cov)
      (left : ChartParam×T → Fin 2 → LeftSpace c hc imm),
    (∀ᶠ t in 𝓝 time,angle (c,t)=ξ t ∧ right (c,t)=r t ∧ left (c,t)=l t) ∧
    ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1∈P.rawSource,
      let Q := fun i => (MarkTensor y.1 h imm) (P.varyingStressEquiv b (c).1 (c).2 hc y.1.1 y.1.2 h imm
        ((MarkRiesz c hc imm).symm (left y i)))
      let original := (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)).map (MarkCot y.1 h).toLinearMap
      let mark := sprayMark ord (μ y.1.2)
      ContDiffAt ℝ ∞ angle y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
      finrank ℝ (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y))=
        finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
      (∀ i,right y i ∈ rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)) ∧
      (∀ i,(MarkCot y.1 h) (right y i)∈original) ∧
      ∀ i η,packetPolarRow (n := n) (M := M) mark.1 ((MarkCot y.1 h) (angle y)) η (Q i).val=0

/-- Both original null equations and all three functions are preserved
along the reference angular curve. The nearby material operator is
supplied by the physical spray. -/
theorem MaterialKernelPatch.original_moving_rows_of_reference
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (time : T) (ψ : T → K) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (square : finrank ℝ (MarkCmp c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u+(ψ time:Cov))))
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u+(ψ t:Cov)
      let right := (rightAt (MarkForms c) (MarkCmp c hc imm) ξ).map (MarkCot c hc).toLinearMap
      let Q := fun i => (MarkTensor c hc imm) ((MarkRiesz c hc imm).symm (l t i))
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) t) ∧ (∀ i,(MarkCot c hc) (r t i)∈right) ∧
        ∀ i η,packetPolarRow (n := n) (M := M) (sprayMark ord (μ (c).2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l := by
  let C₀ := MarkCmp c hc imm
  let riesz := MarkRiesz c hc imm
  let ξ (t : T) := u+(ψ t:Cov)
  let inc (t : T) := ψ t-ψ time
  have eq (t : T) : ξ time+(inc t:Cov)=ξ t := by
    change (u+(ψ time:Cov))+(((ψ t)-(ψ time):K):Cov)=u+(ψ t:Cov)
    rw [Submodule.coe_sub]
    abel
  have base : inc time=0 := sub_self _
  obtain ⟨A,sA,center,read,_⟩ := P.fixed_value_direction_field b width spray (c).1 (c).2 hc imm hf hflag hsite
  have normal : Surjective ((rankQNormalBlock (A c (ξ time))).comp ((A c).comp K.subtypeL)) := by
    change A c = originalDirectionOperator (MarkForms c) C₀ at center
    rw [center]
    exact (original_schur_normal_onto_iff (MarkForms c) C₀ square K (ξ time)).mpr onto
  have eval (p : ChartParam) (h : p∈P.rawSource) (χ v : Cov) (z : LeftSpace c hc imm) :
      ⟪z,A p χ v⟫_ℝ = packetPolarRow (n := n) (M := M) (sprayMark ord (μ p.2)).1 ((MarkCot p h) χ) ((MarkCot p h) v)
        ((MarkTensor p h imm) (P.varyingStressEquiv b (c).1 (c).2 hc p.1 p.2 h imm (riesz.symm z))).val := by
    have pair := originalOpeningRiesz_pair (MarkForms c) C₀ (riesz.symm z) (A p χ v)
    rw [show originalOpeningRiesz (MarkForms c) C₀ (riesz.symm z)=z from riesz.apply_symm_apply z] at pair
    let site := MarkAt p.1 p.2
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) h
    let Q := P.varyingStressEquiv b (c).1 (c).2 hc p.1 p.2 h imm (riesz.symm z)
    refine pair.trans (((read p.1 p.2 h χ).2 v (riesz.symm z)).trans ?_)
    exact (P.toOriginalForm_apply b site hs Q.val χ v).trans
      (congrArg (fun t => packetPolarRow (n := n) (M := M) (μ p.2).1.1
        ((MarkCot p h) χ) ((MarkCot p h) v) t)
        (P.nativeStressAtMark_eq_tensor b p.1 p.2 h imm Q).symm)
  have reference : ∀ᶠ t in 𝓝 time,ContDiffAt ℝ ∞ inc t ∧
      (∀ i,ContDiffAt ℝ ∞ (fun s => r s i) t) ∧ (∀ i,ContDiffAt ℝ ∞ (fun s => l s i) t) ∧
      (∀ i,A c (ξ time+(inc t:Cov)) (r t i)=0) ∧
      ∀ i v,⟪l t i,A c (ξ time+(inc t:Cov)) v⟫_ℝ=0 := by
    filter_upwards [ref] with t h
    rw [eq]
    refine ⟨h.1.sub contDiffAt_const,h.2.1,h.2.2.1,?_,?_⟩
    · intro i
      obtain ⟨v,hv,ev⟩ := h.2.2.2.1 i
      have e : v=r t i := (MarkCot c hc).injective ev
      change r t i∈(A c (ξ t)).ker
      rw [(read (c).1 (c).2 hc (ξ t)).1,←e]
      exact hv
    · intro i v
      rw [eval c hc,P.varyingStressEquiv_self]
      exact h.2.2.2.2 i ((MarkCot c hc) v)
  obtain ⟨χ,rights,lefts,fixed,«near»⟩ :=
    transport_original_ordinary_rows A P.rawSource P.raw_submersion.1 c hc sA (ξ time) K normal
      time inc r l base reference
  let dir (y : ChartParam×T) := ξ time+(χ y:Cov)
  refine ⟨dir,rights,lefts,?_,?_⟩
  · filter_upwards [fixed] with t h
    exact ⟨(congrArg (fun a : K => ξ time+(a:Cov)) h.1).trans (eq t),h.2⟩
  · filter_upwards [«near»] with y h
    obtain ⟨hy,hχ,hr,hl,rz,lz,dim⟩ := h
    have member (i : Fin 2) : rights y i∈rightAt (MarkForms y.1) (MarkCmp y.1 hy imm) (dir y) := by
      rw [←(read y.1.1 y.1.2 hy (dir y)).1]
      exact rz i
    refine ⟨hy,contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp y hχ),hr,hl,?_,member,
      fun i => ⟨_,member i,rfl⟩,?_⟩
    · rw [←(read y.1.1 y.1.2 hy (dir y)).1,←(read (c).1 (c).2 hc (ξ y.2)).1]
      simpa only [eq] using dim
    · intro i η
      obtain ⟨v,rfl⟩ := (MarkCot y.1 hy).surjective η
      exact (eval y.1 hy (dir y) v (lefts y i)).symm.trans (lz i v)

theorem OriginalOpeningReserve.map_in_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P V : (ℝ×ℝ) → (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ} {b : Fin 2 → Fin 2 → ℝ}
    {g h : ℝ×ℝ → Prop} {δ : ℝ} (bought : OriginalOpeningReserve P V b g δ)
    (keep : ∀ y∈Metric.ball ((0,0):ℝ×ℝ) δ,g y → h y) : OriginalOpeningReserve P V b h δ := by
  obtain ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,«on»,tail⟩ := bought
  refine ⟨p,L,t,R,slope,gap,c,cap,price,d,root,H,hp,pb,hL,Lt,tR,Rb,ps,pg,pc,cc,pprice,
    lo,hi,hit,irr,unique,inverse,?_,tail⟩
  intro s hs
  have small : (p,s)∈Metric.ball ((0,0):ℝ×ℝ) δ := by
    have hpos : 0<s := hL.trans_le hs.1
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hp,abs_of_pos hpos] using
      max_lt pb (hs.2.trans_lt Rb)
  exact ⟨keep _ small («on» s hs).1,(«on» s hs).2⟩

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.intrinsicStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation:max "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)


/-- For every angular radius, keep the newly transported rows, the
full projective chart and the old spectral eigenvalues at the very same
positive opening and time. The right and left frames on the reference
slice agree as functions of both reference variables. -/
theorem MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : let pair := L.gaussianMatrices b P names normal basis w j
      let X := columnsOfRealImag (pair.1 0) (pair.1 1)
      let V := columnsOfRealImag (pair.2 0) (pair.2 1)
      9≤((phaseRowGram X V).map Complex.re).rank ∧
        ∃ v : Fin 96 → ℝ,LinearIndependent ℝ (fun i => physicalReadingForms X V i v)) :
    let u := L.u j w
    let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt (W_at w) (C_at w hx) (u+(x:Cov)))=2}
    ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),IsOpen U ∧ 0∈U ∧
      ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → LeftSpace w.1 hx imm)
        (d₂ : Fin 2 → ℝ), (d₂=Pi.single 1 1 ∨ d₂= -Pi.single 1 1) ∧
        let ξ (t : ℝ×ℝ) := u+(ψ t:Cov)
        let tab (y : ℝ×ℝ) := P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2)
          (basis w.1.2) (ξ y) (r y) (l y)
        let chart := (originalAngularChart pivot u gauge).trans (Cot w hx).toContinuousLinearEquiv
        ∀ α : ℝ,0<α → OriginalOpeningReserve (fun y => (tab y).1) (fun y => (tab y).2)
          ![Pi.single 0 (1:ℝ),d₂] (fun y =>
            let x : pivot.read.ker := ⟨(ψ y:Cov),(ψ y).property.2⟩
            x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x ∧
              P.originalMovingOrdinaryAt b w.1 hx imm pivot (ξ y)
                ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign ∧
              P.originalMovingRows b w.1 hx imm y ξ r l) α := by
  intro u ordinary
  obtain ⟨gauge,U,openU,origin,_,_,_,_,_,branch⟩ :=
    L.moving_quadratic_reserve_of_winning_group w hw hx j width spray hflag hsite hf names normal basis schur good
  obtain ⟨ψ,r,l,d₂,hd₂,_,a₀,c₀,c₁,rad,gain,ind,pr,pg,low,rows,buy⟩ := branch
  refine ⟨gauge,U,openU,origin,ψ,r,l,d₂,hd₂,?_⟩
  intro ξ tab chart α hα
  refine OriginalOpeningReserve.mono_radius (β := α) ?_ (min_le_left α rad)
  apply (buy α hα).map_in_ball
  intro y small field
  have loc : Metric.ball ((0,0):ℝ×ℝ) rad∈𝓝 y :=
    Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right α rad) small)
  have ref := (show ∀ᶠ t in 𝓝 y,t ∈ Metric.ball ((0,0):ℝ×ℝ) rad from loc).mono fun t ht => rows.2 t ht
  have square := (AtStress w hx).finrank_eq.symm.trans
    (RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j)
  obtain ⟨angular,physical⟩ := field.1
  obtain ⟨_,_,_,_,_,_,_,regular⟩ := physical
  exact ⟨angular.1,angular.2,field.2,
    P.original_moving_rows_of_reference b width spray w.1 hx imm hf hflag hsite Tang u y ψ r l square regular ref⟩

end Program

end MaterialPatchProofs

#print axioms original_cokernel_graph_recovers
#print axioms transport_original_ordinary_rows
#print axioms MaterialKernelPatch.original_moving_rows_of_reference
#print axioms MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
