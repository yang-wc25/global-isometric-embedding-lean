import CriticalEmbedding.Coefficients.NativeOriginalQuadraticSpectrum
import CriticalEmbedding.SignedPencils.P04.MovingOrdinaryHost

/-! The opened angular locus on the actual original material charts.
Both sides of the Schur comparison use their own held and residual
stress kernels. The reference slice fixes every angular argument. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section Pencil

variable {E X H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Correct the angular coordinate of the moving material pencil.
The same Schur matrix is retained for all angular arguments in the
reference chart, including directions outside the defect locus. -/
theorem original_moving_schur_chart
    (A : E → X →L[ℝ] X →L[ℝ] H) (U : Set E) (opened : IsOpen U)
    (z₀ : E) (mem : z₀∈U) (smooth : ContDiffOn ℝ ∞ A U)
    (ξ : X) (K : Submodule ℝ X)
    (onto : Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp K.subtypeL))) :
    let B := A z₀ ξ
    ∃ θ : E × K → K,(fun a => θ (z₀,a)) =ᶠ[𝓝 0] id ∧
      ∀ᶠ z in 𝓝 (z₀,(0:K)),
        let C := A z.1 (ξ+(θ z:X))
        let C₀ := A z₀ (ξ+(z.2:X))
        z.1∈U ∧ ContDiffAt ℝ ∞ θ z ∧ (fderiv ℝ (fun a => θ (z.1,a)) z.2).IsInvertible ∧
        (rankQBlockA B C).IsInvertible ∧ (rankQBlockA B C₀).IsInvertible ∧
        rankQSchur B C=rankQSchur B C₀ ∧ finrank ℝ C.ker=finrank ℝ C₀.ker := by
  intro B
  let o := (z₀,(0:K))
  let op (z : E × K) := A z.1 (ξ+(z.2:X))
  let S (z : E × K) := rankQSchur B (op z)
  have atBase : op o=B := by simp [op,o,B]
  have domain : ∀ᶠ z : (E×K) in 𝓝 o,z.1∈U :=
    (continuous_fst.tendsto o).eventually (opened.mem_nhds mem)
  have so : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ op z := domain.mono fun z hz =>
    ((smooth.contDiffAt (opened.mem_nhds hz)).comp z contDiffAt_fst).clm_apply
      (contDiffAt_const.add (K.subtypeL.contDiff.contDiffAt.comp z contDiffAt_snd))
  have bInv : (rankQBlockA B B).IsInvertible := by
    rw [rankQBlockA_self]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  have «pi» : ∀ᶠ z in 𝓝 o,(rankQBlockA B (op z)).IsInvertible := by
    have cont := (rankQBlockA_contDiff B).continuous.continuousAt.comp so.self_of_nhds.continuousAt
    exact cont.eventually ((atBase.symm ▸ bInv : (rankQBlockA B (op o)).IsInvertible).eventually_nhds)
  have ss : ∀ᶠ z in 𝓝 o,ContDiffAt ℝ ∞ S z :=
    (so.and «pi»).mono fun z h => (rankQSchur_contDiffAt B _ h.2).comp z h.1
  let v := (A z₀).comp K.subtypeL
  have add (a : K) : op (z₀,0+a)=B+v a := by simp [op,B,v]
  have hd : HasFDerivAt (fun a : K => S (z₀,0+a)) ((rankQNormalBlock B).comp v) 0 := by
    simpa only [S,add] using rankQSchur_hasFDerivAt_add_packet B v
  obtain ⟨θ,here,move⟩ := exists_smooth_schur_level_identification S z₀ 0 _ onto ss hd
  have center : θ o=0 := here.self_of_nhds
  have toNew : Tendsto (fun z : E×K => (z.1,θ z)) (𝓝 o) (𝓝 o) := by
    have hcomp : ContinuousAt (fun z : E×K => (z.1,θ z)) o :=
      continuousAt_fst.prodMk move.self_of_nhds.1.continuousAt
    have h : Tendsto (fun z : E×K => (z.1,θ z)) (𝓝 o) (𝓝 (o.1,θ o)) := hcomp.tendsto
    rw [center] at h
    exact h
  have toOld : Tendsto (fun z : E×K => (z₀,z.2)) (𝓝 o) (𝓝 o) :=
    (continuous_const.prodMk continuous_snd).continuousAt
  refine ⟨θ,here,?_⟩
  filter_upwards [domain,move,toNew.eventually «pi»,toOld.eventually «pi»] with z hz solved fresh old
  have exactSchur : rankQSchur B (op (z.1,θ z))=rankQSchur B (op (z₀,z.2)) := solved.2.1
  have left := (rankQSchurKernelEquiv B (op (z.1,θ z)) fresh).finrank_eq
  have right := (rankQSchurKernelEquiv B (op (z₀,z.2)) old).finrank_eq
  refine ⟨hz,solved.1,solved.2.2,fresh,old,exactSchur,?_⟩
  change finrank ℝ (op (z.1,θ z)).ker=finrank ℝ (op (z₀,z.2)).ker
  rw [←left,←right,exactSchur]

end Pencil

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
local notation:max "MarkCompression" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.intrinsicStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCotangent" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "CmpForms" c:arg => Forms b P (MarkAt (c).1 (c).2)

/-- One local angular correction compares the actual right kernels.
It is anchored on the entire angular slice. The strict sign holds for
all original stresses with nearby coordinates in their own new kernels. -/
def MaterialKernelPatch.originalMovingOrdinaryAt
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ) : Prop :=
  let K := piv.read.ker
  let E₀ := CubicKernelCoordinates (MarkCompression c hc imm).ker
  let σ₀ := cubicKernelCoordinatesEquiv _ σ
  ∃ θ : ChartParam × K → K,(fun a => θ (c,a)) =ᶠ[𝓝 0] id ∧
    ∀ᶠ y : ((ChartParam × K) × E₀) in 𝓝 ((c,(0:K)),σ₀),
      ∃ h : y.1.1∈P.rawSource,
        let v := ξ+(θ y.1:Cov)
        let ref := ξ+(y.1.2:Cov)
        let mark := sprayMark ord (μ y.1.1.2)
        let Q := P.varyingStressEquiv b (c).1 (c).2 hc y.1.1.1 y.1.1.2 h imm
          ((cubicKernelCoordinatesEquiv _).symm y.2)
        ContDiffAt ℝ ∞ θ y.1 ∧ (fderiv ℝ (fun x => θ (y.1.1,x)) y.1.2).IsInvertible ∧
          piv.read v=1 ∧
          finrank ℝ (rightAt (CmpForms y.1.1) (MarkCompression y.1.1 h imm) v)=
            finrank ℝ (rightAt (CmpForms c) (MarkCompression c hc imm) ref) ∧
          0<sign*originalSquare (I := IM) mark.1 ((MarkCotangent y.1.1 h) v) ((MarkTensor y.1.1 h imm) Q).val

/-- Use the actual material zero-order pencil and its actual angular
normal. The full angular coordinates, the raw sphere parameter and the
material point all vary on the resulting neighborhood. -/
theorem MaterialKernelPatch.original_moving_ordinary_at
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (piv : CubicWitnessPivot Cov ℝ) (ξ : Cov) (σ : (MarkCompression c hc imm).ker) (sign : ℝ)
    (gauge : piv.read ξ=1) (R : Submodule ℝ Cov) (inside : R≤piv.read.ker)
    (square : finrank ℝ (MarkCompression c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (CmpForms c) R (MarkCompression c hc imm) ξ))
    (positive : 0<sign*originalSquare (I := IM) (sprayMark ord (μ (c).2)).1
      ((MarkCotangent c hc) ξ) ((MarkTensor c hc imm) σ).val) :
    P.originalMovingOrdinaryAt b c hc imm piv ξ σ sign := by
  let K := piv.read.ker
  let C₀ := MarkCompression c hc imm
  let S₀ := CubicKernelCoordinates C₀.ker
  let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
  let σ₀ : S₀ := cubicKernelCoordinatesEquiv _ σ
  obtain ⟨A,smooth,center,restore,_⟩ := P.fixed_value_direction_field b width spray (c).1 (c).2 hc imm hf hflag hsite
  have narrow : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp R.subtypeL)) := by
    change A c = originalDirectionOperator (CmpForms c) C₀ at center
    rw [center]
    exact (original_schur_normal_onto_iff (CmpForms c) C₀ square R ξ).mpr onto
  have wide : Surjective ((rankQNormalBlock (A c ξ)).comp ((A c).comp K.subtypeL)) := by
    intro y
    obtain ⟨r,hr⟩ := narrow y
    exact ⟨⟨(r:Cov),inside r.property⟩,hr⟩
  obtain ⟨angle,fix,vary⟩ := original_moving_schur_chart A P.rawSource P.raw_submersion.1 c hc smooth ξ K wide
  let z₀ : (ChartParam × K) × S₀ := ((c,0),σ₀)
  let direction (t : ChartParam × K) := ξ+(angle t:Cov)
  let signed (t : (ChartParam × K) × S₀) :=
    sign * coefficientPair C₀.ker (A t.1.1 (direction t.1) (direction t.1)) t.2
  have exactSign (p : ChartParam) (hp : p∈P.rawSource) (v : Cov) (s : S₀) :
      (0<sign*coefficientPair C₀.ker (A p v v) s) ↔
      0<sign*originalSquare (I := IM) (sprayMark ord (μ p.2)).1 ((MarkCotangent p hp) v)
        ((MarkTensor p hp imm) (P.varyingStressEquiv b (c).1 (c).2 hc p.1 p.2 hp imm
          ((cubicKernelCoordinatesEquiv _).symm s))).val := by
    let Q := P.varyingStressEquiv b (c).1 (c).2 hc p.1 p.2 hp imm ((cubicKernelCoordinatesEquiv _).symm s)
    let site := MarkAt p.1 p.2
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    have pol : pencilAt (CmpForms p) (MarkCompression p hp imm) v v Q =
        packetPolarRow (n := n) (M := M) (μ p.2).1.1 ((MarkCotangent p hp) v) ((MarkCotangent p hp) v)
          ((MarkTensor p hp imm) Q).val :=
      (P.toOriginalForm_apply b site hs Q.val v v).trans
        (congrArg (fun t => packetPolarRow (n := n) (M := M) (μ p.2).1.1
          ((MarkCotangent p hp) v) ((MarkCotangent p hp) v) t)
          (P.nativeStressAtMark_eq_tensor b p.1 p.2 hp imm Q).symm)
    have val := (coefficientPair_apply C₀.ker (A p v v) s).trans
      (((restore p.1 p.2 hp v).2 v ((cubicKernelCoordinatesEquiv C₀.ker).symm s)).trans
        (pol.trans (HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M (μ p.2).1.1)
          ((MarkTensor p hp imm) Q).val ((MarkCotangent p hp) v))))
    exact iff_of_eq (congrArg (fun t : ℝ => 0<sign*t) val)
  have ξ₀ : direction (c,0)=ξ := by
    have h : angle (c,0)=0 := fix.self_of_nhds
    simp [direction,h]
  have start : 0<signed z₀ := by
    change 0<sign*coefficientPair C₀.ker (A c (direction (c,0)) (direction (c,0))) σ₀
    rw [ξ₀]
    apply (exactSign c hc ξ σ₀).mpr
    simpa only [σ₀,LinearEquiv.symm_apply_apply,P.varyingStressEquiv_self] using positive
  have «near» := vary.self_of_nhds
  have sdir : ContinuousAt direction (c,0) :=
    continuousAt_const.add (K.subtypeL.continuousAt.comp «near».2.1.continuousAt)
  have first : ContinuousAt (fun t : (ChartParam × K) × S₀ => A t.1.1) z₀ :=
    (smooth.continuousOn.continuousAt (P.raw_submersion.1.mem_nhds hc)).comp
      (continuousAt_fst.comp continuousAt_fst)
  have dir : ContinuousAt (fun t : (ChartParam × K) × S₀ => direction t.1) z₀ := sdir.comp continuousAt_fst
  have cs : ContinuousAt signed z₀ :=
    continuousAt_const.mul (((coefficientPair C₀.ker).continuousAt.comp
      ((first.clm_apply dir).clm_apply dir)).clm_apply continuousAt_snd)
  refine ⟨angle,fix,?_⟩
  have all := (continuous_fst.tendsto z₀).eventually vary
  filter_upwards [all,cs.eventually (Ioi_mem_nhds start)] with t ht posSig
  let hp := ht.1
  let v := direction t.1
  let w := ξ+(t.1.2:Cov)
  refine ⟨hp,ht.2.1,ht.2.2.1,?_,?_,(exactSign _ hp v t.2).mp posSig⟩
  · rw [map_add,show piv.read (angle t.1:Cov)=0 from (angle t.1).property,add_zero,gauge]
  · change finrank ℝ (rightAt (CmpForms t.1.1) (MarkCompression t.1.1 hp imm) v)=finrank ℝ (rightAt (CmpForms c) (MarkCompression c hc imm) w)
    rw [←(restore t.1.1.1 t.1.1.2 hp v).1,←(restore (c).1 (c).2 hc w).1]
    exact ht.2.2.2.2.2.2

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

def MaterialKernelPatch.RawSignedProgram.movingOrdinaryQuadraticReserveAt
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let native := Native w hx
  let τ' := native ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧ finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      (∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0) ∧
      L.ordinaryReserveWhere w hx j names normal basis (fun v g =>
        let x : pivot.read.ker := ⟨(v:Cov),v.property.2⟩
        ((x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) ∧ g) ∧
          P.originalMovingOrdinaryAt b w.1 hx imm pivot (u+(v:Cov))
            ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)) sign)

theorem MaterialKernelPatch.RawSignedProgram.moving_quadratic_reserve_of_winning_group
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
    L.movingOrdinaryQuadraticReserveAt w hx j names (normal w.1.2) (basis w.1.2) := by

  obtain ⟨gauge,U,opened,origin,acc,dim,signs,single,mixed,branch⟩ :=
    L.ordinary_quadratic_reserve_of_winning_group w hw hx j hf names normal basis schur good
  obtain ⟨ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,bought⟩ := branch
  refine ⟨gauge,U,opened,origin,acc,dim,signs,single,mixed,ψ,r,l,d₂,hd₂,center,
    a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,?_⟩
  let σ := (AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  have square := (AtStress w hx).finrank_eq.symm.trans
    (RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j)
  intro α hα
  apply (bought α hα).map
  intro y paid
  obtain ⟨planeMem,normalized,positive,rank,right,polar,left,regular⟩ := paid.2
  exact ⟨paid,P.original_moving_ordinary_at b width spray w.1 hx imm hf hflag hsite pivot
    (L.u j w+(ψ y:Cov)) σ sign normalized Tang inf_le_right square regular positive⟩

end Program
end MaterialPatchProofs

section PhysicalMarks

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {base : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {sign : ℝ}
local notation "At" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "Pick" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "OpAt" P:arg p:arg a:arg ha:arg => (P).cubicCompression b p (Pick P p a)
  ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance ordinaryMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

theorem OriginalGaussianUnitAt.moving_ordinary_quadratic_reserve (y : At)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : OrdinaryPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.movingOrdinaryQuadraticReserveAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (n := n) (M := M) (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  let normal := fun (x : ChartSpace) => originalGaussianBasis (n := n) (M := M) (f := f) imm (μ x).1.1
  let coords := fun (x : ChartSpace) => originalGaussianTangent b (μ x).1.1
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,j,mem,hit,
    L.moving_quadratic_reserve_of_winning_group (w.1.val,w.2) mem w.1.property j width spray hflag hsite hf Names normal coords schur ⟨rank,ind⟩⟩

end PhysicalMarks

#print axioms original_moving_schur_chart
#print axioms MaterialKernelPatch.original_moving_ordinary_at
#print axioms OriginalGaussianUnitAt.moving_ordinary_quadratic_reserve

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
