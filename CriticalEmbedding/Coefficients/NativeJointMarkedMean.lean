import CriticalEmbedding.Coefficients.NativeAngularSheetMeans
import CriticalEmbedding.Coefficients.NativeUnitKernelTransport
import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets
import CriticalEmbedding.Coefficients.NativeInstalledCubicRows
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.Smoothing.FrozenAffineFramePrice
import CriticalEmbedding.Convergence.Smoothing.MixedDerivativeTransport
import CriticalEmbedding.Convergence.Smoothing.FixedMomentParameterOrder
import CriticalEmbedding.Convergence.Smoothing.CompactNativeTransitions
import CriticalEmbedding.Convergence.Smoothing.NativeChartTransitions
import CriticalEmbedding.Endpoint.AngularTaylorCubature

/-! Joint marked mean columns, Gaussian raw parameter tubes, frozen host
weighted spatial jets, and terminal nonordinary output projections, extracted
along a clean dependency boundary from `NativePurchasedShapeHistory`. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open Stress NativeStress CriticalEmbedding.Endpoint Continuation
open Installation Installation.NativeAccelerationJets Installation.TerminalShapeBudget Installation.PolarGap Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing NewBatch01 NewBatch09
open MeasureTheory Metric NewBatch06 GlobalEmbedding.Upgrade Correction.Phase1 CriticalEmbedding.Endpoint.GaussianPrimary
open scoped MeasureTheory ComplexOrder MatrixOrder

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  {F : M → (CriticalEmbedding.E (criticalDim n))} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ} {h : ℕ}
  {N : NormalMeanChart Fibre h F e σ} {y : (CriticalEmbedding.E n)} {hy : y ∈ N.domain}
  {Ω : Type*} [MeasurableSpace Ω]

section JointMarkedMean

open MeasureTheory Metric SignedPencils.P04 CriticalEmbedding.ThirdBatch06
open CriticalEmbedding.Convergence.Smoothing
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JFrame" => (JOut →L[ℝ] CriticalEmbedding.E (criticalDim n))
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
local notation "JHost" => (JRaw × JFrame)
local notation "JDual" => StrongDual ℝ Fibre
private local instance instNormedAddCommGroupJOutMap :
    NormedAddCommGroup (Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceJOutMap :
    NormedSpace ℝ (Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupJDer :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceJDer :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupModelDual :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceModelDual :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance instNormedAddCommGroupModelForm :
    NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance instNormedSpaceModelForm :
    NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] CriticalEmbedding.E n →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

/-- The ambient normal vector uses the actual frame and both entries of
the measured covector. No choice of frame coordinates is made here. -/
def jointPhysicalGround (C : Fibre →L[ℝ] JOut) (frame : JFrame)
    (ξ u : StrongDual ℝ Model) : CriticalEmbedding.E (criticalDim n) :=
  frame ((InnerProductSpace.toDual ℝ JOut).symm
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u)))


/-- The full original Gaussian parameters before the spatial width is
inserted. The first coordinate is the actual angular displacement,
so every sampling radius, including zero, is read from one function. -/
def jointPhysicalGaussianRaw (p : NativeMarkSource r cell.d × JHost) :
    StrongDual ℝ Model ×
      ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
        ((Model→L[ℝ]Model→L[ℝ]ℝ) ×
          (CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)))) :=
  let raw := p.2.1
  let pt := (raw,cell.sectionPoint raw+p.1)
  let ξ := src.chart (1,cell.angle pt)
  let coord := EuclideanSpace.equiv (Fin n) ℝ
  (ξ,(markHessianForm (cell.hessian pt) coord Complex.imCLM,
    (markHessianForm (cell.hessian pt) coord Complex.reCLM,
      (jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt 0),
       jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt 1)))))

private theorem jointPhysicalGaussianRaw_paid
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    {w : JRaw} (t : NativeMarkSource r cell.d)
    (within : (w,cell.sectionPoint w+t)∈cell.guard)
    (onto : Surjective w.2.1) (bought : cell.works tensor metric basis src μ L w) (b : JFrame) :
    ContDiffAt ℝ ∞ (jointPhysicalGaussianRaw tensor metric basis src cell) (t,(w,b)) ∧
      ∀ u:Model,u≠0 →
        0<(jointPhysicalGaussianRaw tensor metric basis src cell (t,(w,b))).2.1 u u := by
  let Θ := NativeMarkSource r cell.d
  let p : Θ×JHost := (t,(w,b))
  let raw : Θ×JHost → JRaw := fun x=>x.2.1
  let pt : Θ×JHost → JRaw×Θ := fun x=>(raw x,cell.sectionPoint (raw x)+x.1)
  let ξ := fun x:Θ×JHost=>src.chart (1,cell.angle (pt x))
  let ground := fun i (x:Θ×JHost)=>
    jointPhysicalGround tensor metric (raw x).2.1 x.2.2 (ξ x) (cell.right (pt x) i)
  have sr : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.sectionPoint (raw x)) p :=
    bought.2.1.comp p sr.contDiffAt
  have sp : ContDiffAt ℝ ∞ pt p :=
    sr.contDiffAt.prodMk (sec.add contDiff_fst.contDiffAt)
  have face : ContDiffAt ℝ ∞ ξ p :=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds within)).comp p sp))
  have hess : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.hessian (pt x)) p :=
    (rg.2.2.1.contDiffAt (og.mem_nhds within)).comp p sp
  have forms (part:ℂ→L[ℝ]ℝ) :
      ContDiffAt ℝ ∞ (fun x:Θ×JHost=>
        markHessianForm (cell.hessian (pt x)) (EuclideanSpace.equiv (Fin n) ℝ) part) p := by
    have entries (i j:Fin n) : ContDiffAt ℝ ∞ (fun x:Θ×JHost=>cell.hessian (pt x) i j) p :=
      contDiffAt_pi.mp (contDiffAt_pi.mp hess i) j
    unfold markHessianForm materialPhaseBilinear
    fun_prop
  have row : ContDiff ℝ ∞ (fun x:Θ×JHost=>(raw x).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sr)
  have inv := (metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have gr (i:Fin 2) : ContDiffAt ℝ ∞ (ground i) p := by
    have ri := ((rg.1 i).contDiffAt (og.mem_nhds within)).comp p sp
    have mixed := face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p ri)
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.clm_apply
      (sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inv))
  refine ⟨face.prodMk ((forms Complex.imCLM).prodMk
    ((forms Complex.reCLM).prodMk ((gr 0).prodMk (gr 1)))),?_⟩
  have physical := (bought.2.2.2.2.2.2.2.2.2.2.2.1 (pt p) within).1
  exact markHessianForm_definite (cell.hessian (pt p)) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1



/-- A paid open raw box gives the actual smooth locus of the complete
Gaussian parameters. The angular coordinate is the original
displacement and the guard is checked before composition. -/
theorem jointPhysicalGaussianRaw_smooth_domain
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w) :
    let U:Set (NativeMarkSource r cell.d × JHost) :=
      {p | p.2.1∈O ∧ (p.2.1,cell.sectionPoint p.2.1+p.1)∈cell.guard}
    IsOpen U ∧ ContDiffOn ℝ ∞ (jointPhysicalGaussianRaw tensor metric basis src cell) U := by
  intro U
  let Θ:=NativeMarkSource r cell.d
  let raw:Θ×JHost→JRaw:=fun p=>p.2.1
  let pt:Θ×JHost→JRaw×Θ:=fun p=>(raw p,cell.sectionPoint (raw p)+p.1)
  let base:Set (Θ×JHost):=raw ⁻¹' O
  have sr:ContDiff ℝ ∞ raw:=contDiff_fst.comp contDiff_snd
  have ob:IsOpen base:=opened.preimage sr.continuous
  have sec:ContDiffOn ℝ ∞ (fun p:Θ×JHost=>cell.sectionPoint (raw p)) base:=by
    intro p hp
    exact ((bought (raw p) hp).2.1.comp p sr.contDiffAt).contDiffWithinAt
  have sp:ContDiffOn ℝ ∞ pt base:=
    sr.contDiffOn.prodMk (sec.add contDiffOn_fst)
  have op:IsOpen U:=isOpen_iff_mem_nhds.mpr fun p hp=>
    inter_mem (ob.mem_nhds hp.1)
      ((sp.contDiffAt (ob.mem_nhds hp.1)).continuousAt.preimage_mem_nhds (og.mem_nhds hp.2))
  refine ⟨op,?_⟩
  intro p hp
  exact (jointPhysicalGaussianRaw_paid tensor metric basis src cell positive L μ og rg
    p.1 hp.2 (onto p.2.1 hp.1) (bought p.2.1 hp.1) p.2.2).1.contDiffWithinAt

/-- Reading the joint parameters at an actual normal chart gives its
two original ambient ground vectors. The stem and angular point are
unchanged, and the real and imaginary forms come from the same Hessian. -/
theorem jointPhysicalGaussianRaw_at_chart
    (N₀:NormalMeanChart Fibre h F e σ) (y₀:Model) (stem:A)
    (a:ℝ) (θ:NativeMarkSource r cell.d)
    (hs:N₀.stress=tensor) (hm:N₀.metric y₀=metric) :
    let raw:JRaw := (stem,(N₀.row y₀,fderiv ℝ N₀.row y₀))
    let pt := (raw,cell.sectionPoint raw+a • θ)
    let ξ := src.chart (1,cell.angle pt)
    let coord := EuclideanSpace.equiv (Fin n) ℝ
    jointPhysicalGaussianRaw tensor metric basis src cell (a • θ,(raw,N₀.frame y₀)) =
      (ξ,(markHessianForm (cell.hessian pt) coord Complex.imCLM,
        (markHessianForm (cell.hessian pt) coord Complex.reCLM,
          (N₀.groundVector y₀ ξ (cell.right pt 0),N₀.groundVector y₀ ξ (cell.right pt 1))))) := by
  intro raw pt ξ coord
  simp only [jointPhysicalGaussianRaw,jointPhysicalGround,NormalMeanChart.groundVector,hs,hm] <;> rfl


/-- Evaluate the original Gaussian covector while the material stem,
whole row, whole derivative and normal frame all vary. -/
def jointPhysicalHaarIntegrand (a : ℝ) (p : NativeMarkSource r cell.d × JHost) : JDual :=
  let raw := p.2.1
  let pt := (raw,cell.sectionPoint raw + a • p.1)
  let ξ := src.chart (1,cell.angle pt)
  let ground := fun i : Fin 2 =>
    jointPhysicalGround tensor metric raw.2.1 p.2.2 ξ (cell.right pt i)
  let H := markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  (nativeGaussianMass H * (1/2:ℝ) * (‖ground 0‖^2+‖ground 1‖^2)) •
    mixedStressCovector tensor ξ ξ

def jointPhysicalHaarColumn (a : ℝ) (L : Set (NativeMarkSource r cell.d))
    (μ : Measure (NativeMarkSource r cell.d)) (z : JHost) : JDual :=
  ∫ θ : L,jointPhysicalHaarIntegrand tensor metric basis src cell a (θ.val,z) ∂compactMaterialHaar L μ

/-- Agreement is for the complete covector. In particular the ambient
frame is evaluated at the same material point as the two polarizations. -/
theorem jointPhysicalHaarColumn_at_chart
    (a : ℝ) (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (N₀ : NormalMeanChart Fibre h F e σ) (y₀ : Model) (stem : A)
    (hs : N₀.stress=tensor) (hm : N₀.metric y₀=metric) :
    let raw : JRaw := (stem,(N₀.row y₀,fderiv ℝ N₀.row y₀))
    let pt := fun t : L => (raw,cell.sectionPoint raw+a • t.val)
    let mark := fun t : L =>
      let ξ := src.chart (1,cell.angle (pt t))
      let H := markHessianForm (cell.hessian (pt t)) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
      N₀.complexColumnMark y₀ ξ (cell.right (pt t) 0) (cell.right (pt t) 1)
        (1*nativeGaussianMass H*1)
    jointPhysicalHaarColumn tensor metric basis src cell a L μ (raw,N₀.frame y₀)=
      N₀.primaryColumn y₀ (compactMaterialHaar L μ) mark := by
  intro raw pt mark
  unfold jointPhysicalHaarColumn NormalMeanChart.primaryColumn
  apply integral_congr_ae
  filter_upwards with θ
  dsimp only [mark]
  rw [N₀.complexColumnMark_value]
  simp only [NormalMeanChart.groundEnergy,NormalMeanChart.groundVector,hs,hm,one_mul,mul_one] <;> rfl

/-- On an open box of paid raw triples the actual angular sections and
their Hessians give a jointly smooth Haar column. The variable normal
frame is a full ambient operator and need not be fixed over the box. -/
theorem jointPhysicalHaarColumn_scale_smooth
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O : Set (ℝ×JHost)) (opened : IsOpen O) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (sur : ∀ z∈O,Surjective z.2.1.2.1)
    (bought : ∀ z∈O,cell.works tensor metric basis src μ L z.2.1)
    (fits:∀ z∈O,∀ t∈L,(z.2.1,cell.sectionPoint z.2.1+z.1 • t)∈cell.guard) :
    ContDiffOn ℝ ∞ (fun z:ℝ×JHost=>jointPhysicalHaarColumn tensor metric basis src cell z.1 L μ z.2) O := by
  classical
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ) := (compactMaterialHaar_spec L μ compact).1
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×(ℝ×JHost) → JRaw := fun p => p.2.2.1
  let section₀ : Θ×(ℝ×JHost) → Θ := fun p => cell.sectionPoint (raw p)
  let point : Θ×(ℝ×JHost) → JRaw×Θ := fun p => (raw p,section₀ p+p.2.1 • p.1)
  let base : Set (Θ×(ℝ×JHost)) := Prod.snd ⁻¹' O
  let W : Set (Θ×(ℝ×JHost)) := base ∩ point ⁻¹' cell.guard
  have bo : IsOpen base := opened.preimage continuous_snd
  have sraw : ContDiff ℝ ∞ raw := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have sec : ContDiffOn ℝ ∞ section₀ base := by
    intro p hp
    exact ((bought p.2 hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have sp : ContDiffOn ℝ ∞ point base :=
    sraw.contDiffOn.prodMk (sec.add ((contDiff_fst.comp contDiff_snd).contDiffOn.smul contDiffOn_fst))
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (bo.mem_nhds hp.1) ((sp.contDiffAt (bo.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (og.mem_nhds hp.2))
  have sw := sp.mono (show W⊆base from inter_subset_left)
  have within : MapsTo point W cell.guard := fun _ hp => hp.2
  let face := fun p : Θ×(ℝ×JHost) => src.chart (1,cell.angle (point p))
  have faceReg : ContDiffOn ℝ ∞ face W :=
    src.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (rg.2.2.2.comp sw within))
  have sr (j : Fin 2) := (rg.1 j).comp sw within
  have hess := rg.2.2.1.comp sw within
  have sample (p : Θ×(ℝ×JHost)) (hp : p∈W) :=
    ((bought p.2 hp.1).2.2.2.2.2.2.2.2.2.2.2.1 (point p) hp.2).1
  have massReg := nativeHessian_standard_mass_smoothOn W (fun p => cell.hessian (point p))
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hess i) j)
    (fun p hp => (sample p hp).2.2.1) (fun p hp => (sample p hp).2.2.2.2.1)
  have rowReg : ContDiff ℝ ∞ (fun p : Θ×(ℝ×JHost) => (raw p).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sraw)
  have inverse : ContDiffOn ℝ ∞ (fun p : Θ×(ℝ×JHost) => metricRowRightInverse metric (raw p).2.1) W := by
    intro p hp
    exact ((metricRowRightInverse_smooth metric positive _ (sur p.2 hp.1)).comp p rowReg.contDiffAt).contDiffWithinAt
  let ground := fun i (p : Θ×(ℝ×JHost)) =>
    jointPhysicalGround tensor metric (raw p).2.1 p.2.2.2 (face p) (cell.right (point p) i)
  have groundReg (i : Fin 2) : ContDiffOn ℝ ∞ (ground i) W := by
    have mixed : ContDiffOn ℝ ∞
        (fun p => mixedStressCovector tensor (face p) (cell.right (point p) i)) W :=
      faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn (sr i))
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.clm_apply
      (sharp.toContinuousLinearMap.contDiff.comp_contDiffOn (mixed.clm_comp inverse))
  have pair : ContDiffOn ℝ ∞ (fun p => mixedStressCovector tensor (face p) (face p)) W :=
    faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn faceReg)
  have energy : ContDiffOn ℝ ∞ (fun p => ‖ground 0 p‖^2+‖ground 1 p‖^2) W := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((groundReg 0).inner ℝ (groundReg 0)).add ((groundReg 1).inner ℝ (groundReg 1))
  have smooth : ContDiffOn ℝ ∞ (fun p:Θ×(ℝ×JHost)=>jointPhysicalHaarIntegrand tensor metric basis src cell p.2.1 (p.1,p.2.2)) W :=
    ((massReg.mul contDiffOn_const).mul energy).smul pair
  have image (z₀ : ℝ×JHost) (hz : z₀∈O) (t : L) : (t.val,z₀)∈W := by
    exact ⟨hz,fits z₀ hz t.val t.property⟩
  exact compact_parameter_integral_smoothOn (compactMaterialHaar L μ) W ow O opened _
    smooth Subtype.val continuous_subtype_val image


/-- Smoothness at a fixed positive displacement. -/
theorem jointPhysicalHaarColumn_smooth
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (a : ℝ) (ha : 0<a) (small : a≤cell.scale)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O : Set JHost) (opened : IsOpen O) (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (sur : ∀ z∈O,Surjective z.1.2.1)
    (bought : ∀ z∈O,cell.works tensor metric basis src μ L z.1) :
    ContDiffOn ℝ ∞ (jointPhysicalHaarColumn tensor metric basis src cell a L μ) O := by
  classical
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ) := (compactMaterialHaar_spec L μ compact).1
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×JHost → JRaw := fun p => p.2.1
  let section₀ : Θ×JHost → Θ := fun p => cell.sectionPoint (raw p)
  let point : Θ×JHost → JRaw×Θ := fun p => (raw p,section₀ p+a • p.1)
  let base : Set (Θ×JHost) := Prod.snd ⁻¹' O
  let W : Set (Θ×JHost) := base ∩ point ⁻¹' cell.guard
  have bo : IsOpen base := opened.preimage continuous_snd
  have sraw : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffOn ℝ ∞ section₀ base := by
    intro p hp
    exact ((bought p.2 hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have sp : ContDiffOn ℝ ∞ point base :=
    sraw.contDiffOn.prodMk (sec.add (contDiffOn_fst.const_smul a))
  have ow : IsOpen W := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem (bo.mem_nhds hp.1) ((sp.contDiffAt (bo.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
      (og.mem_nhds hp.2))
  have sw := sp.mono (show W⊆base from inter_subset_left)
  have within : MapsTo point W cell.guard := fun _ hp => hp.2
  let face := fun p : Θ×JHost => src.chart (1,cell.angle (point p))
  have faceReg : ContDiffOn ℝ ∞ face W :=
    src.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (rg.2.2.2.comp sw within))
  have sr (j : Fin 2) := (rg.1 j).comp sw within
  have hess := rg.2.2.1.comp sw within
  have sample (p : Θ×JHost) (hp : p∈W) :=
    ((bought p.2 hp.1).2.2.2.2.2.2.2.2.2.2.2.1 (point p) hp.2).1
  have massReg := nativeHessian_standard_mass_smoothOn W (fun p => cell.hessian (point p))
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp hess i) j)
    (fun p hp => (sample p hp).2.2.1) (fun p hp => (sample p hp).2.2.2.2.1)
  have rowReg : ContDiff ℝ ∞ (fun p : Θ×JHost => (raw p).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sraw)
  have inverse : ContDiffOn ℝ ∞ (fun p : Θ×JHost => metricRowRightInverse metric (raw p).2.1) W := by
    intro p hp
    exact ((metricRowRightInverse_smooth metric positive _ (sur p.2 hp.1)).comp p rowReg.contDiffAt).contDiffWithinAt
  let ground := fun i (p : Θ×JHost) =>
    jointPhysicalGround tensor metric (raw p).2.1 p.2.2 (face p) (cell.right (point p) i)
  have groundReg (i : Fin 2) : ContDiffOn ℝ ∞ (ground i) W := by
    have mixed : ContDiffOn ℝ ∞
        (fun p => mixedStressCovector tensor (face p) (cell.right (point p) i)) W :=
      faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn (sr i))
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffOn.clm_apply
      (sharp.toContinuousLinearMap.contDiff.comp_contDiffOn (mixed.clm_comp inverse))
  have pair : ContDiffOn ℝ ∞ (fun p => mixedStressCovector tensor (face p) (face p)) W :=
    faceReg.clm_comp ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.comp_contDiffOn faceReg)
  have energy : ContDiffOn ℝ ∞ (fun p => ‖ground 0 p‖^2+‖ground 1 p‖^2) W := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((groundReg 0).inner ℝ (groundReg 0)).add ((groundReg 1).inner ℝ (groundReg 1))
  have smooth : ContDiffOn ℝ ∞ (jointPhysicalHaarIntegrand tensor metric basis src cell a) W :=
    ((massReg.mul contDiffOn_const).mul energy).smul pair
  have image (z₀ : JHost) (hz : z₀∈O) (t : L) : (t.val,z₀)∈W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := bought z₀ hz
    exact ⟨hz,(fiber a ha small).1 t.property⟩
  exact compact_parameter_integral_smoothOn (compactMaterialHaar L μ) W ow O opened _
    smooth Subtype.val continuous_subtype_val image


/-- A cell purchased on a union of full raw balls has a smaller closed
tube carrying uniform prices in every shape, jet, stem and frame
direction. The centers assigned to this particular cell can form an
open part of the nominal compact family. -/
theorem jointPhysicalHaarColumn_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v) (a : ℝ) (ha : 0<a) (small : a≤cell.scale)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard) (ρ bmax : ℝ) (hρ : 0<ρ)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw, dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∀ J:ℕ,∃ price>0,∀ v∈V,∀ w : JRaw,dist w v≤δ₀ →
      ∀ b : JFrame,‖b‖≤bmax →
        let f := jointPhysicalHaarColumn tensor metric basis src cell a L μ
        ‖f (w,b)‖≤price ∧ ∀ k≤J,‖iteratedFDeriv ℝ k f (w,b)‖≤price := by
  classical
  let «near» : Set JRaw := ⋃ v : V,Metric.ball (v:JRaw) ρ
  have hon : IsOpen «near» := isOpen_iUnion fun _ => Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w => w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  obtain ⟨d,hd,stable⟩ := compact_full_row_rank_radius (row '' B) (kB.image cr)
    (by rintro _ ⟨v,hv,rfl⟩; exact onto v hv)
  let δ₀ := min d (ρ/3)
  have hd₀ : 0<δ₀ := lt_min hd (by positivity)
  have gap : δ₀<ρ := (min_le_right _ _).trans_lt (by linarith)
  let tube : Set JRaw := (fun p:JRaw×JRaw => p.1+p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0:JRaw) δ₀)
  have closedV : IsCompact (closure V) :=
    kB.of_isClosed_subset isClosed_closure (closure_minimal inside kB.isClosed)
  have kt : IsCompact tube :=
    (closedV.prod (isCompact_closedBall (0:JRaw) δ₀)).image (continuous_fst.add continuous_snd)
  let O : Set JHost := {z | z.1∈«near» ∧ Surjective z.1.2.1}
  have oo : IsOpen O := (hon.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  have room (w : JRaw) (hw : w∈tube) : w∈«near» ∧ Surjective (row w) := by
    obtain ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩ := hw
    have hu : ‖u‖≤δ₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : dist (x+u) x ≤ δ₀ := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (ρ-δ₀) (sub_pos.mpr gap)
    refine ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr ?_⟩,?_⟩
    · exact (dist_triangle _ x _).trans_lt (by linarith)
    · have base : x∈B := (closure_minimal inside kB.isClosed) inV
      apply stable _ ⟨x,base,rfl⟩ _
      have dc : dist (row (x+u)) (row x) ≤ dist (x+u) x :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact (show ‖row (x+u)-row x‖≤δ₀ by simpa only [dist_eq_norm] using dc.trans dx).trans
        (min_le_left _ _)
  let K₀ : Set JHost := tube ×ˢ Metric.closedBall (0:JFrame) bmax
  have k₀ : IsCompact K₀ := kt.prod (isCompact_closedBall _ _)
  have sub : K₀⊆O := fun z hz => room z.1 hz.1
  let f₁ := jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have reg : ContDiffOn ℝ ∞ f₁ O := by
    apply jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha small L compact μ O oo og rg
      (fun z hz => hz.2)
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz.1
    exact bought v.val v.property z.1 (Metric.mem_ball.mp hv).le
  refine ⟨δ₀,hd₀,gap.le,?_⟩
  intro J
  obtain ⟨price,hp,bnd⟩ := compactChartFiniteOrders J (fun _ : Unit => f₁)
    (fun _ => K₀) (fun _ => O) (fun _ => k₀) (fun _ => oo) (fun _ => sub)
    (fun _ => reg.of_le (by simp))
  refine ⟨price,hp,?_⟩
  intro v hv w hw b hb
  have mem : (w,b)∈K₀ := by
    refine ⟨⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hw
    · change v+(w-v)=w
      abel
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hb
  refine ⟨?_,fun k hk => bnd () k hk (w,b) mem⟩
  simpa only [norm_iteratedFDeriv_zero] using bnd () 0 (Nat.zero_le _) (w,b) mem

private theorem joint_ground_pair_pos
    (C : Fibre →L[ℝ] JOut) (dC : Model →L[ℝ] Fibre →L[ℝ] JOut)
    (b : JFrame) (inject : Injective b) (ξ : StrongDual ℝ Model)
    (right : Fin 2 → StrongDual ℝ Model) (left : Fin 2 → Fibre)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (physical : NativePhysicalSampleAt tensor metric basis C dC ξ right left H) :
    0 < ‖jointPhysicalGround tensor metric C b ξ (right 0)‖^2 +
        ‖jointPhysicalGround tensor metric C b ξ (right 1)‖^2 := by
  by_contra hbad
  have sum := le_of_not_gt hbad
  have null (i : Fin 2) : jointPhysicalGround tensor metric C b ξ (right i) = 0 := by
    apply norm_eq_zero.mp
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [norm_nonneg (jointPhysicalGround tensor metric C b ξ (right 0)),
      norm_nonneg (jointPhysicalGround tensor metric C b ξ (right 1)),
      sq_nonneg ‖jointPhysicalGround tensor metric C b ξ (right 0)‖,sq_nonneg ‖jointPhysicalGround tensor metric C b ξ (right 1)‖]
  let coeff := fun i => metricRowCoefficient metric C
    (mixedStressCovector tensor ξ (right i))
  have coeffZero (i : Fin 2) : coeff i = 0 := by
    let sharp := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)
    apply sharp.symm.injective
    apply inject
    exact (null i).trans (by simp only [map_zero])
  let T := nativePhysicalPair tensor metric basis C dC ξ right left
  have second : T.2 = 0 := by
    have each (i : Fin 2) :
        (fullShapeJetTable tensor metric basis (C,dC) ξ (right i) left).2 = 0 := by
      ext a b
      change coeff i (dC (basis a) (left b)) = 0
      simp only [coeffZero,ContinuousLinearMap.zero_apply]
    change openedRightTable _ = 0
    simp only [each,openedRightTable,physicalRightColumns,Fintype.linearCombination_apply_single,one_smul] <;> rfl
  have gram : (phaseRowGram T.1 T.2).PosDef := physical.2.2.2.2.2.2.1
  have diagonal := gram.diag_pos (i:=0)
  have zero : phaseRowGram T.1 T.2 0 0 = 0 := by rw [second]; simp [phaseRowGram]
  exact diagonal.ne' zero

def jointHaarWeight (a : ℝ) (p : NativeMarkSource r cell.d × JHost) : ℝ :=
  let pt := (p.2.1,cell.sectionPoint p.2.1+a • p.1)
  let ξ := src.chart (1,cell.angle pt)
  let ground := fun i : Fin 2 => jointPhysicalGround tensor metric p.2.1.2.1 p.2.2 ξ (cell.right pt i)
  let H := markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  nativeGaussianMass H * (1/2:ℝ) * (‖ground 0‖^2+‖ground 1‖^2)

theorem jointHaarWeight_paid
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (a : ℝ)
    (L : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    {w : JRaw} (t : NativeMarkSource r cell.d) (within : (w,cell.sectionPoint w+a • t)∈cell.guard)
    (onto : Surjective w.2.1) (bought : cell.works tensor metric basis src μ L w) (b : JFrame) :
    let p : NativeMarkSource r cell.d × JHost := (t,(w,b))
    ContinuousAt (jointHaarWeight tensor metric basis src cell a) p ∧
    ContinuousAt (jointPhysicalHaarIntegrand tensor metric basis src cell a) p ∧
    (Injective b → 0<jointHaarWeight tensor metric basis src cell a p) := by
  intro p
  let Θ := NativeMarkSource r cell.d
  let raw : Θ×JHost → JRaw := fun x => x.2.1
  let pt : Θ×JHost → JRaw×Θ := fun x => (raw x,cell.sectionPoint (raw x)+a • x.1)
  let ξ := fun x : Θ×JHost => src.chart (1,cell.angle (pt x))
  let ground := fun i (x : Θ×JHost) =>
    jointPhysicalGround tensor metric (raw x).2.1 x.2.2 (ξ x) (cell.right (pt x) i)
  have sample := bought.2.2.2.2.2.2.2.2.2.2.2.1
  have hp : pt p∈cell.guard := within
  have sr : ContDiff ℝ ∞ raw := contDiff_fst.comp contDiff_snd
  have sec : ContDiffAt ℝ ∞ (fun x : Θ×JHost => cell.sectionPoint (raw x)) p :=
    bought.2.1.comp p sr.contDiffAt
  have sp : ContDiffAt ℝ ∞ pt p := sr.contDiffAt.prodMk
    (sec.add (contDiff_fst.contDiffAt.const_smul a))
  have face : ContDiffAt ℝ ∞ ξ p :=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds hp)).comp p sp))
  have massSmooth := nativeHessian_standard_mass_smoothOn cell.guard cell.hessian
    (fun i j => contDiffOn_pi.mp (contDiffOn_pi.mp rg.2.2.1 i) j)
    (fun x hx => (sample x hx).1.2.2.1) (fun x hx => (sample x hx).1.2.2.2.2.1)
  have hm := (massSmooth.contDiffAt (og.mem_nhds hp)).comp p sp
  have row : ContDiff ℝ ∞ (fun x : Θ×JHost => (raw x).2.1) :=
    contDiff_fst.comp (contDiff_snd.comp sr)
  have inv := (metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have gr (i : Fin 2) : ContDiffAt ℝ ∞ (ground i) p := by
    have ri := ((rg.1 i).contDiffAt (og.mem_nhds hp)).comp p sp
    have mixed := face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p ri)
    let sharp := (InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact (contDiff_snd.comp contDiff_snd).contDiffAt.clm_apply
      (sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inv))
  have weights : ContinuousAt (jointHaarWeight tensor metric basis src cell a) p :=
    (hm.continuousAt.mul continuousAt_const).mul
      ((((gr 0).continuousAt.norm.pow 2).add ((gr 1).continuousAt.norm.pow 2)))
  have square := face.clm_comp
    ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p face)
  refine ⟨weights,weights.smul square.continuousAt,?_⟩
  intro inject
  have test := (sample (pt p) hp).1
  have damping := markHessianForm_definite (cell.hessian (pt p)) (EuclideanSpace.equiv (Fin n) ℝ)
    test.2.2.1 test.2.2.2.2.1
  exact mul_pos (mul_pos (nativeGaussianMass_pos _ damping) (by norm_num))
    (joint_ground_pair_pos tensor metric basis w.2.1 w.2.2 b inject (ξ p)
      (cell.right (pt p)) (cell.left (pt p)) (cell.hessian (pt p)) test)


private theorem compact_signed_raw_tube (ρ : ℝ) (hρ : 0<ρ)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ H : Set JRaw, IsCompact H ∧
      (∀ v∈V,∀ w,dist w v≤δ₀ → w∈H) ∧
      ∀ w∈H,Surjective w.2.1 ∧ ∃ v∈V,dist w v<ρ := by
  classical
  let «near» : Set JRaw := ⋃ v : V,Metric.ball (v:JRaw) ρ
  have hon : IsOpen «near» := isOpen_iUnion fun _ => Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w => w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  obtain ⟨d,hd,stable⟩ := compact_full_row_rank_radius (row '' B) (kB.image cr)
    (by rintro _ ⟨v,hv,rfl⟩; exact onto v hv)
  let δ₀ := min d (ρ/3)
  have hd₀ : 0<δ₀ := lt_min hd (by positivity)
  have gap : δ₀<ρ := (min_le_right _ _).trans_lt (by linarith)
  let tube : Set JRaw := (fun p:JRaw×JRaw => p.1+p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0:JRaw) δ₀)
  have closedV : IsCompact (closure V) :=
    kB.of_isClosed_subset isClosed_closure (closure_minimal inside kB.isClosed)
  have kt : IsCompact tube :=
    (closedV.prod (isCompact_closedBall (0:JRaw) δ₀)).image (continuous_fst.add continuous_snd)
  have room (w : JRaw) (hw : w∈tube) : w∈«near» ∧ Surjective (row w) := by
    obtain ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩ := hw
    have hu : ‖u‖≤δ₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : dist (x+u) x ≤ δ₀ := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (ρ-δ₀) (sub_pos.mpr gap)
    refine ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr ?_⟩,?_⟩
    · exact (dist_triangle _ x _).trans_lt (by linarith)
    · have base : x∈B := (closure_minimal inside kB.isClosed) inV
      apply stable _ ⟨x,base,rfl⟩ _
      have dc : dist (row (x+u)) (row x) ≤ dist (x+u) x :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact (show ‖row (x+u)-row x‖≤δ₀ by simpa only [dist_eq_norm] using dc.trans dx).trans
        (min_le_left _ _)
  refine ⟨δ₀,hd₀,gap.le,tube,kt,?_,?_⟩
  · intro v hv w hw
    refine ⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero] using hw
    · change v+(w-v)=w
      abel
  · intro w hw
    obtain ⟨hn,hs⟩ := room w hw
    obtain ⟨v,m⟩ := mem_iUnion.mp hn
    exact ⟨hs,v.val,v.property,Metric.mem_ball.mp m⟩

/-- Every original Haar scale down to zero uses one positive Gaussian
weight on the same compact family. The center itself supplies the
missing angular endpoint at scale zero. -/
theorem compact_joint_signed_weight
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ strength frameBound : ℝ) (hs : 0<strength) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    ∃ lam₀>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
      (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      lam₀≤jointHaarWeight tensor metric basis src cell a (t,(w,b)) := by
  classical
  let Θ := NativeMarkSource r cell.d
  let offsets : Set Θ := (fun p:ℝ×Θ => p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ko : IsCompact offsets := (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames : Set JFrame := {b | ‖b‖≤frameBound ∧ ∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖}
  let V := offsets ×ˢ (H ×ˢ frames)
  have kv : IsCompact V := ko.prod (kH.prod (compact_held_normal_frames strength frameBound))
  let weight := jointHaarWeight tensor metric basis src cell 1
  have atV (z : Θ×JHost) (hz : z∈V) : ContinuousAt weight z ∧ 0<weight z := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard := by
      rw [one_smul,←off]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases az : a=0
      · simpa only [az,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm az)) (ha.2.trans small)).1 ht
    have inj : Injective z.2.2 := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v zero
      by_contra nonzero
      have lower := hz.2.2.2 v
      rw [zero,norm_zero] at lower
      exact (not_lt_of_ge lower) (mul_pos (inv_pos.mpr hs) (norm_pos_iff.mpr nonzero))
    have price := jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2
    exact ⟨price.1,price.2.2 inj⟩
  obtain ⟨lam₀,hlam,low⟩ : ∃ lam₀>0,∀ z∈V,lam₀≤weight z := by
    by_cases ne : V.Nonempty
    · obtain ⟨p,hp,minimal⟩ := kv.exists_isMinOn ne (fun z hz => (atV z hz).1.continuousWithinAt)
      exact ⟨weight p,(atV p hp).2,fun _ hz => minimal hz⟩
    · exact ⟨1,zero_lt_one,fun z hz => False.elim (ne ⟨z,hz⟩)⟩
  refine ⟨lam₀,hlam,?_⟩
  intro a ha t ht w hw b hb coercive
  have mem : (a • t,(w,b))∈V := ⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,hb,coercive⟩
  simpa only [weight,jointHaarWeight,one_smul] using low _ mem


/-- A single actual Haar measure and sampling cell retain a positive
integrated sign on a whole tube of raw triples. The lower bound is
chosen before its angular scale, physical frame, stress and late stem. -/
theorem jointPhysicalHaarColumn_signed_tube_before_strength
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass : 0<μ L)
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw,dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∀ strength:ℝ,0<strength → ∃ floor>0,∀ v∈V,∀ w : JRaw,dist w v≤δ₀ →
      ∀ b:JFrame,‖b‖≤frameBound → (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
        (∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t)); ρ≤sg*mixedStressCovector tensor ξ ξ q) →
        floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b) q := by
  classical
  obtain ⟨δ₀,hd,lδ,H,kH,inc,raw⟩ := compact_signed_raw_tube ρ hρ B V kB inside onto
  have works (w:JRaw) (hw:w∈H) : cell.works tensor metric basis src μ L w := by
    obtain ⟨v,hv,close⟩ := (raw w hw).2
    exact bought v hv w close.le
  refine ⟨δ₀,hd,lδ,?_⟩
  intro strength hs
  obtain ⟨lam₀,hlam,paid⟩ := compact_joint_signed_weight tensor metric basis src cell positive
    L compact μ og rg ρ strength frameBound hs small H kH (fun w hw => (raw w hw).1) works
  let ν := compactMaterialHaar L μ
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec L μ compact).1
  have nz : 0<ν univ := original_body_mass μ L compact mass
  have positiveMass : 0<ν.real univ := ENNReal.toReal_pos nz.ne' (measure_ne_top ν univ)
  refine ⟨lam₀*ρ*ν.real univ,mul_pos (mul_pos hlam hρ) positiveMass,?_⟩
  intro v hv w close b hb lower a ha haρ q sg signed
  have hw := inc v hv w close
  have work := works w hw
  let f₁ := fun t:L => jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b))
  have ct : Continuous f₁ := continuous_iff_continuousAt.mpr fun t => by
    have more := work
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := more
    have hit := (fiber a ha (haρ.trans small)).1 t.property
    have atPoint := (jointHaarWeight_paid tensor metric basis src cell positive a L μ og rg
      t.val hit (raw w hw).1 work b).2.1
    let lifted : L → NativeMarkSource r cell.d × JHost := fun θ => (θ.val,(w,b))
    have liftCont : Continuous lifted := continuous_subtype_val.prodMk continuous_const
    exact ContinuousAt.comp (f := lifted) (x := t) atPoint liftCont.continuousAt
  have ih : Integrable f₁ ν := by
    rw [←integrableOn_univ]
    exact ct.continuousOn.integrableOn_compact isCompact_univ
  have compare (t:L) : lam₀*ρ≤sg*f₁ t q := by
    let ξ := src.chart (1,cell.angle (w,cell.sectionPoint w+a • t.val))
    let weight := jointHaarWeight tensor metric basis src cell a (t.val,(w,b))
    have lw : lam₀≤weight := paid a ⟨ha.le,haρ⟩ t t.property w hw b hb lower
    have ltq : ρ≤sg*mixedStressCovector tensor ξ ξ q := signed t t.property
    calc
      lam₀*ρ ≤ weight*(sg*mixedStressCovector tensor ξ ξ q) :=
        mul_le_mul lw ltq hρ.le (hlam.le.trans lw)
      _ = sg*f₁ t q := by change _=sg*(weight*mixedStressCovector tensor ξ ξ q); ring
  have hi := integral_mono (integrable_const (lam₀*ρ))
    (((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp ih).const_mul sg) compare
  change lam₀*ρ*ν.real univ≤sg*(∫ t,f₁ t ∂ν) q
  rw [ContinuousLinearMap.integral_apply ih,←integral_const_mul]
  simpa only [integral_const,smul_eq_mul,mul_comm (ν.real univ) (lam₀*ρ),ContinuousLinearMap.apply_apply] using hi

theorem jointPhysicalHaarColumn_signed_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass : 0<μ L)
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ strength frameBound : ℝ) (hρ : 0<ρ) (hs : 0<strength) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w : JRaw,dist w v≤ρ → cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ floor>0,∀ v∈V,∀ w : JRaw,dist w v≤δ₀ →
      ∀ b:JFrame,‖b‖≤frameBound → (∀ u:JOut,strength⁻¹*‖u‖≤‖b u‖) →
      ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
        (∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t)); ρ≤sg*mixedStressCovector tensor ξ ξ q) →
        floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b) q := by
  obtain ⟨δ₀,hδ,small,purchase⟩:=
    jointPhysicalHaarColumn_signed_tube_before_strength tensor metric basis src cell positive
      L compact μ mass og rg ρ frameBound hρ small B V kB inside onto bought
  exact ⟨δ₀,hδ,small,purchase strength hs⟩


/-- Bound the whole Gaussian covector for every angular scale in the closed
interval. At scale zero the angular point is the original chosen section. -/
private theorem compact_joint_haar_column_upper
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    ∃ M₀>0,∀ a∈Icc 0 ρ,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
      ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀ := by
  classical
  let Θ := NativeMarkSource r cell.d
  let shifts : Set Θ := (fun p:ℝ×Θ => p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ks : IsCompact shifts :=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let K₀ := shifts ×ˢ (H ×ˢ Metric.closedBall (0:JFrame) frameBound)
  have kk : IsCompact K₀ := ks.prod (kH.prod (isCompact_closedBall _ _))
  let fn := jointPhysicalHaarIntegrand tensor metric basis src cell 1
  have atShift (z:Θ×JHost) (hz:z∈K₀) : ContinuousAt fn z := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,shift⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard := by
      rw [one_smul,←shift]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases atZero : a=0
      · simpa only [atZero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm atZero)) (ha.2.trans small)).1 ht
    exact (jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2).2.1
  obtain ⟨bound,cap⟩ := kk.bddAbove_image
    (show ContinuousOn (fun z=>‖fn z‖) K₀ from fun z hz=>(atShift z hz).norm.continuousWithinAt)
  let ν := compactMaterialHaar L μ
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν := (compactMaterialHaar_spec L μ compact).1
  have nonneg : 0≤ν.real univ := ENNReal.toReal_nonneg
  refine ⟨1+ν.real univ*max bound 0,by positivity,?_⟩
  intro a ha w hw b hb
  let lift : L → Θ×JHost := fun t=>(a • t.val,(w,b))
  have hLift : ∀ t, lift t∈K₀ := by
    intro t
    exact ⟨⟨(a,t.val),⟨ha,t.property⟩,rfl⟩,hw,
      by simpa only [Metric.mem_closedBall,dist_zero_right] using hb⟩
  have liftCont : Continuous lift :=
    (continuous_subtype_val.const_smul a).prodMk continuous_const
  have cf : Continuous (fun t=>fn (lift t)) :=
    continuous_iff_continuousAt.mpr fun t=>(atShift _ (hLift t)).comp liftCont.continuousAt
  have ih : Integrable (fun t=>fn (lift t)) ν := by
    rw [←integrableOn_univ]
    exact cf.continuousOn.integrableOn_compact isCompact_univ
  have same (t:L) :
      jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b))=fn (lift t) := by
    simp only [fn,lift,jointPhysicalHaarIntegrand,one_smul]
  change ‖∫ t:L,jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,b)) ∂ν‖≤_
  simp_rw [same]
  calc
    ‖∫ t:L,fn (lift t) ∂ν‖ ≤ ∫ t:L,‖fn (lift t)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _:L,max bound 0 ∂ν :=
      integral_mono ih.norm (integrable_const _) (fun t=>
        (cap ⟨lift t,hLift t,rfl⟩).trans (le_max_left _ _))
    _ = ν.real univ*max bound 0 := by simp only [integral_const,smul_eq_mul]
    _ ≤ 1+ν.real univ*max bound 0 := by linarith


/-- A single whole-row perturbation radius and coefficient norm cover all
angular scales, including the center, before the scale is chosen. -/
theorem jointPhysicalHaarColumn_uniform_scale_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ M₀>0,
      (∀ v∈V,∀ w:JRaw,dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 ρ,∀ v∈V,∀ w:JRaw,dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k (jointPhysicalHaarColumn tensor metric basis src cell a L μ) (w,b)‖≤price := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨M₀,hM,bound⟩ := compact_joint_haar_column_upper tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,M₀,hM,fun v hv w close b hb a ha=>
    bound a ha w (contain v hv w close) b hb,?_⟩
  intro J
  let nearRaw : Set JRaw := ⋃ v:V,Metric.ball (v:JRaw) ρ
  have hon : IsOpen nearRaw := isOpen_iUnion fun _=>Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w=>w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  let W : Set JHost := {z | z.1∈nearRaw ∧ Surjective z.1.2.1}
  have ow : IsOpen W := (hon.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  let K₀ := H ×ˢ Metric.closedBall (0:JFrame) frameBound
  have kk : IsCompact K₀ := kH.prod (isCompact_closedBall _ _)
  have kw : K₀⊆W := by
    intro z hz
    obtain ⟨v,hv,close⟩ := («near» z.1 hz.1).2
    exact ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr close⟩,(«near» z.1 hz.1).1⟩
  let Θ:=NativeMarkSource r cell.d
  let Base:=ℝ×JHost
  let raw:Base×Θ→JRaw:=fun p=>p.1.2.1
  let pt:Base×Θ→JRaw×Θ:=fun p=>(raw p,cell.sectionPoint (raw p)+p.1.1 • p.2)
  let base:Set (Base×Θ):={p | p.1.2∈W}
  let G:Set (Base×Θ):=base∩pt ⁻¹' cell.guard
  have openBase:IsOpen base:=ow.preimage (continuous_snd.comp continuous_fst)
  have ok(w:JHost)(hw:w∈W):cell.works tensor metric basis src μ L w.1:=by
    obtain ⟨v,insideV⟩:=mem_iUnion.mp hw.1
    exact bought v.val v.property w.1 (Metric.mem_ball.mp insideV).le
  have sraw:ContDiff ℝ ∞ raw:=contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have sec:ContDiffOn ℝ ∞ (fun p:Base×Θ=>cell.sectionPoint (raw p)) base:=by
    intro p hp
    exact ((ok _ hp).2.1.comp p sraw.contDiffAt).contDiffWithinAt
  have ptReg:ContDiffOn ℝ ∞ pt base:=sraw.contDiffOn.prodMk
    (sec.add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul contDiffOn_snd))
  have openG:IsOpen G:=ptReg.continuousOn.isOpen_inter_preimage openBase og
  let U:Set Base:={z|z.2∈W ∧ ∀t∈L,(z,t)∈G}
  have opened:IsOpen U:=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have sub:({z}:Set Base)×ˢL⊆G:=by rintro ⟨_,t⟩ ⟨rfl,ht⟩; exact hz.2 t ht
    obtain ⟨V₀,V₁,oV,_,center,support,within⟩:=
      generalized_tube_lemma isCompact_singleton compact openG sub
    filter_upwards [(ow.preimage continuous_snd).mem_nhds hz.1,oV.mem_nhds (center (mem_singleton z))]
      with q hq inV
    exact ⟨hq,fun t ht=>within ⟨inV,support ht⟩⟩
  let shell:Set Base:=Icc 0 ρ ×ˢ K₀
  have admissible:shell⊆U:=by
    intro z hz
    have good:=ok z.2 (kw hz.2)
    refine ⟨kw hz.2,fun t ht=>⟨kw hz.2,?_⟩⟩
    change (z.2.1,cell.sectionPoint z.2.1+z.1 • t)∈cell.guard
    by_cases zero:z.1=0
    · simpa only [zero,zero_smul,add_zero] using good.1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=good
      exact (fiber z.1 (lt_of_le_of_ne hz.1.1 (Ne.symm zero)) (hz.1.2.trans small)).1 ht
  let F:Base→JDual:=fun z=>jointPhysicalHaarColumn tensor metric basis src cell z.1 L μ z.2
  have regular:ContDiffOn ℝ ∞ F U:=jointPhysicalHaarColumn_scale_smooth tensor metric basis src cell
    positive L compact μ U opened og rg (fun z hz=>hz.1.2) (fun z hz=>ok z.2 hz.1)
    (fun z hz t ht=>(hz.2 t ht).2)
  have kShell:IsCompact shell:=isCompact_Icc.prod kk
  have each(k:ℕ):∃ B₀>0,∀z∈shell,‖iteratedFDeriv ℝ k (fun q=>F (z.1,q)) z.2‖≤B₀:=by
    let inc:=ContinuousLinearMap.inr ℝ ℝ JHost
    obtain ⟨c,_,capAll⟩:=compactChartFiniteOrders k (fun _:Unit=>F)
      (fun _=>shell) (fun _=>U) (fun _=>kShell) (fun _=>opened) (fun _=>admissible)
      (fun _=>regular.of_le (by simp))
    have cap (z:Base) (hz:z∈shell) : ‖iteratedFDeriv ℝ k F z‖≤c := capAll () k le_rfl z hz
    have sliceLe (z:Base) (hz:z∈U) :
        ‖iteratedFDeriv ℝ k (fun q=>F (z.1,q)) z.2‖≤‖iteratedFDeriv ℝ k F z‖*‖inc‖^k:=by
      let base₀:Base:=(z.1,0)
      let shifted:=fun w:Base=>F (base₀+w)
      let zone:Set Base:=(fun w:Base=>base₀+w) ⁻¹' U
      have op:IsOpen zone:=opened.preimage (continuous_const.add continuous_id)
      have sh:ContDiffOn ℝ ∞ shifted zone:=regular.comp (contDiffOn_const.add contDiffOn_id) (fun _ h=>h)
      have domain:IsOpen (inc ⁻¹' zone):=op.preimage inc.continuous
      have path(q:JHost):base₀+inc q=(z.1,q):=Prod.ext (add_zero z.1) (zero_add q)
      have atZ:inc z.2∈zone:=by change base₀+inc z.2∈U; rwa [path]
      have rule:=inc.iteratedFDerivWithin_comp_right sh op.uniqueDiffOn domain.uniqueDiffOn atZ
        (i:=k) (by simp)
      rw [iteratedFDerivWithin_of_isOpen k domain atZ,
        iteratedFDerivWithin_of_isOpen k op atZ] at rule
      have same:(fun q=>F (z.1,q))=shifted ∘ inc:=funext fun q=>congrArg F (path q).symm
      rw [same,rule]
      have shiftEq:iteratedFDeriv ℝ k shifted (inc z.2)=iteratedFDeriv ℝ k F z:=by
        change iteratedFDeriv ℝ k (fun q=>F (base₀+q)) (inc z.2)=_
        rw [iteratedFDeriv_comp_add_left,path]
      rw [shiftEq]
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ k F z).norm_compContinuousLinearMap_le (fun _:Fin k=>inc)
    refine ⟨max (c*‖inc‖^k) 1,zero_lt_one.trans_le (le_max_right _ _),fun z hz=>?_⟩
    have hc:‖iteratedFDeriv ℝ k F z‖≤c:=cap z hz
    exact ((sliceLe z (admissible hz)).trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (ContinuousLinearMap.opNorm_nonneg inc) _))).trans (le_max_left _ _)
  choose fee positiveFee cap using each
  let price:=∑k∈Finset.range (J+1),fee k
  have term {k:ℕ} (hk:k≤J):fee k≤price:=Finset.single_le_sum
    (fun j _=>(positiveFee j).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨price,(positiveFee 0).trans_le (term (Nat.zero_le _)),?_⟩
  intro a ha v hv w hw frame boundFrame k hk
  exact (cap k (a,(w,frame)) ⟨ha,contain v hv w hw,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using boundFrame⟩).trans (term hk)

/-- At a prescribed displacement, project the uniform tube price. -/
theorem jointPhysicalHaarColumn_upper_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ M₀>0,
      (∀ v∈V,∀ w:JRaw,dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,b)‖≤M₀) ∧
      ∀ a∈Ioc 0 ρ,∀ J:ℕ,∃ price>0,∀ v∈V,∀ w:JRaw,dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k (jointPhysicalHaarColumn tensor metric basis src cell a L μ) (w,b)‖≤price := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨M₀,hM,bound⟩ := compact_joint_haar_column_upper tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,M₀,hM,fun v hv w close b hb a ha=>
    bound a ha w (contain v hv w close) b hb,?_⟩
  intro a ha J
  let nearRaw : Set JRaw := ⋃ v:V,Metric.ball (v:JRaw) ρ
  have hon : IsOpen nearRaw := isOpen_iUnion fun _=>Metric.isOpen_ball
  let row : JRaw → Fibre →L[ℝ] JOut := fun w=>w.2.1
  have cr : Continuous row := continuous_fst.comp continuous_snd
  let W : Set JHost := {z | z.1∈nearRaw ∧ Surjective z.1.2.1}
  have ow : IsOpen W := (hon.preimage continuous_fst).inter
    (CriticalEmbedding.Stress.isOpen_surjective_finite_target.preimage (cr.comp continuous_fst))
  let K₀ := H ×ˢ Metric.closedBall (0:JFrame) frameBound
  have kk : IsCompact K₀ := kH.prod (isCompact_closedBall _ _)
  have kw : K₀⊆W := by
    intro z hz
    obtain ⟨v,hv,close⟩ := («near» z.1 hz.1).2
    exact ⟨mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball.mpr close⟩,(«near» z.1 hz.1).1⟩
  let columnAt := jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have reg : ContDiffOn ℝ ∞ columnAt W := by
    apply jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha.1 (ha.2.trans small)
      L compact μ W ow og rg (fun z hz=>hz.2)
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz.1
    exact bought v.val v.property z.1 (Metric.mem_ball.mp hv).le
  obtain ⟨price,hp,allJets⟩ := compactChartFiniteOrders J (fun _:Unit=>columnAt)
    (fun _=>K₀) (fun _=>W) (fun _=>kk) (fun _=>ow) (fun _=>kw) (fun _=>reg.of_le (by simp))
  refine ⟨price,hp,?_⟩
  intro v hv w close b hb k hk
  exact allJets () k hk (w,b)
    ⟨contain v hv w close,by simpa only [Metric.mem_closedBall,dist_zero_right] using hb⟩



/-- The original Hessian has one positive quadratic floor on the compact
raw tube. Its complete Gaussian parameters have finite joint prices on
that same tube. The floor and tube precede all derivative orders and all
angular sampling scales. Empty parameter bodies and dimension zero use
the same statement. -/
private theorem compact_joint_gaussian_raw
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (small : ρ≤cell.scale)
    (H : Set JRaw) (kH : IsCompact H) (onto : ∀ w∈H,Surjective w.2.1)
    (bought : ∀ w∈H,cell.works tensor metric basis src μ L w) :
    let raw := jointPhysicalGaussianRaw tensor metric basis src cell
    ∃ lam>0,
      (∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ b:JFrame,‖b‖≤frameBound →
        ∀ u:Model,lam*‖u‖^2≤(raw (a • t,(w,b))).2.1 u u) ∧
      ∀ J:ℕ,∃ price>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,
        ∀ b:JFrame,‖b‖≤frameBound → ∀ k≤J,
          ‖iteratedFDeriv ℝ k raw (a • t,(w,b))‖≤price := by
  classical
  intro raw
  let Θ := NativeMarkSource r cell.d
  let offsets : Set Θ := (fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ ×ˢ L)
  have ko : IsCompact offsets :=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames : Set JFrame := Metric.closedBall 0 frameBound
  let V : Set (Θ×JHost) := offsets ×ˢ (H ×ˢ frames)
  have kv : IsCompact V := ko.prod (kH.prod (isCompact_closedBall _ _))
  have atV (z:Θ×JHost) (hz:z∈V) :
      ContDiffAt ℝ ∞ raw z ∧ ∀ u:Model,u≠0 → 0<(raw z).2.1 u u := by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩ := hz.1
    have work := bought z.2.1 hz.2.1
    have hit : (z.2.1,cell.sectionPoint z.2.1+z.1)∈cell.guard := by
      rw [←off]
      by_cases az:a=0
      · simpa only [az,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm az)) (ha.2.trans small)).1 ht
    exact jointPhysicalGaussianRaw_paid tensor metric basis src cell positive L μ og rg
      z.1 hit (onto _ hz.2.1) work z.2.2
  let sphereBody := V ×ˢ Metric.sphere (0:Model) 1
  have ks : IsCompact sphereBody := kv.prod (isCompact_sphere _ _)
  have cr : ContinuousOn raw V := fun z hz=>(atV z hz).1.continuousAt.continuousWithinAt
  have form : ContinuousOn (fun q:(Θ×JHost)×Model=>(raw q.1).2.1) sphereBody :=
    cr.snd.fst.comp continuous_fst.continuousOn (fun _ h=>h.1)
  have cont : ContinuousOn (fun q:(Θ×JHost)×Model=>(raw q.1).2.1 q.2 q.2) sphereBody :=
    (form.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨lam,hlam,unit⟩ := ks.exists_forall_le' cont (a:=0) (by
    intro q hq
    apply (atV q.1 hq.1).2 q.2
    intro zero
    have h := hq.2
    simpa [zero] using h)
  have floor (p:Θ×JHost) (hp:p∈V) (y:Model) : lam*‖y‖^2≤(raw p).2.1 y y := by
    by_cases z:y=0
    · simp [z]
    have pos := norm_pos_iff.mpr z
    let u := ‖y‖⁻¹ • y
    have nu : ‖u‖=1 := by
      simp [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr pos.le),pos.ne']
    have read := unit (p,u) ⟨hp,by simpa [Metric.mem_sphere,dist_zero_right] using nu⟩
    have recover : ‖y‖ • u=y := by simp [u,smul_smul,pos.ne']
    have scale : (raw p).2.1 y y=‖y‖^2*(raw p).2.1 u u := by
      calc _ = (raw p).2.1 (‖y‖ • u) (‖y‖ • u) := by rw [recover]
           _ = _ := by simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul];ring
    rw [scale,mul_comm lam]
    exact mul_le_mul_of_nonneg_left read (sq_nonneg _)
  have placed (a:ℝ) (ha:a∈Icc 0 ρ) (t:Θ) (ht:t∈L) (w:JRaw) (hw:w∈H)
      (b:JFrame) (hb:‖b‖≤frameBound) : (a • t,(w,b))∈V :=
    ⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,by simpa only [frames,Metric.mem_closedBall,dist_zero_right] using hb⟩
  refine ⟨lam,hlam,fun a ha t ht w hw b hb=>floor _ (placed a ha t ht w hw b hb),?_⟩
  intro J
  let U₀ : Set (Θ×JHost) := interior {p | ContDiffAt ℝ (J : ℕ∞ω) raw p}
  have hU₀ : IsOpen U₀ := isOpen_interior
  have hVU₀ : V ⊆ U₀ := fun p hp => mem_interior_iff_mem_nhds.mpr
    (((atV p hp).1.of_le (m := (J : ℕ∞ω)) (by simp)).eventually (by simp))
  have hregU₀ : ContDiffOn ℝ J raw U₀ := fun p hp =>
    (show ContDiffAt ℝ (J : ℕ∞ω) raw p from interior_subset hp).contDiffWithinAt
  obtain ⟨price,hprice,bounds⟩ := compactChartFiniteOrders J (fun _:Unit=>raw)
    (fun _=>V) (fun _=>U₀) (fun _=>kv) (fun _=>hU₀) (fun _=>hVU₀) (fun _=>hregU₀)
  exact ⟨price,hprice,fun a ha t ht w hw b hb k hk => bounds () k hk _ (placed a ha t ht w hw b hb)⟩

/-- A smaller closed neighborhood of the original nominal compact set
pays the pointwise Gaussian Hessian and all full joint derivatives,
without using a later selected coefficient record's floor. -/
theorem jointPhysicalGaussianRaw_tube
    (positive : ∀ v:Fibre,v≠0→0<metric v v)
    (L : Set (NativeMarkSource r cell.d)) (compact : IsCompact L)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ frameBound : ℝ) (hρ : 0<ρ) (small : ρ≤cell.scale)
    (B V : Set JRaw) (kB : IsCompact B) (inside : V⊆B) (onto : ∀ v∈B,Surjective v.2.1)
    (bought : ∀ v∈V,∀ w:JRaw,dist w v≤ρ→cell.works tensor metric basis src μ L w) :
    let raw := jointPhysicalGaussianRaw tensor metric basis src cell
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ lam>0,
      (∀ v∈V,∀ w:JRaw,dist w v≤δ₀ → ∀ b:JFrame,‖b‖≤frameBound →
        ∀ a∈Icc 0 ρ,∀ t∈L,∀ u:Model,lam*‖u‖^2≤(raw (a • t,(w,b))).2.1 u u) ∧
      ∀ J:ℕ,∃ price>0,∀ v∈V,∀ w:JRaw,dist w v≤δ₀ →
        ∀ b:JFrame,‖b‖≤frameBound → ∀ a∈Icc 0 ρ,∀ t∈L,∀ k≤J,
          ‖iteratedFDeriv ℝ k raw (a • t,(w,b))‖≤price := by
  intro raw
  obtain ⟨δ₀,hd,below,H,kH,contain,«near»⟩ :=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  obtain ⟨lam,hlam,floor,jets⟩ := compact_joint_gaussian_raw tensor metric basis src cell
    positive L compact μ og rg ρ frameBound small H kH (fun w hw=>(«near» w hw).1) (by
      intro w hw
      obtain ⟨v,hv,close⟩ := («near» w hw).2
      exact bought v hv w close.le)
  refine ⟨δ₀,hd,below,lam,hlam,?_,?_⟩
  · intro v hv w hw b hb a ha t ht
    exact floor a ha t ht w (contain v hv w hw) b hb
  · intro J
    obtain ⟨price,hp,pay⟩ := jets J
    exact ⟨price,hp,fun v hv w hw b hb a ha t ht k hk=>
      pay a ha t ht w (contain v hv w hw) b hb k hk⟩


/-- The host contains the actual full row, its actual spatial derivative
and the same ambient normal frame. Only the material stem is frozen. -/
def frozen_mean_host (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (z:Model) : JHost :=
  (frozen_mean_jet N₀ stem z,N₀.frame z)

theorem frozen_mean_host_smooth (N₀:NormalMeanChart Fibre h F e σ) (stem:A) :
    ContDiffOn ℝ ∞ (frozen_mean_host N₀ stem) N₀.domain :=
  (frozen_mean_jet_smooth N₀ stem).prodMk N₀.frameSmooth


/-- A separately purchased derivative-row budget enters the original
host directly. In particular an early bound for that field is retained
without replacing it by a quotient of a later observation width. -/
theorem frozen_mean_host_weighted_of_jet (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R R₁ S:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (derivativePrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v Z (frozen_mean_host N₀ stem)
      (max (max ‖stem‖ (max R R₁)) S) := by
  have derivativeSmooth:=N₀.rowSmooth.fderiv_of_isOpen N₀.openDomain (m:=∞) (by simp)
  have pairPaid:=weighted_jet_pair N₀.row (fderiv ℝ N₀.row) N₀.openDomain
    N₀.rowSmooth derivativeSmooth inside v J rowPrice derivativePrice
  have rawPaid:=weighted_jet_pair (fun _ : Model=>stem)
    (fun z=>(N₀.row z,fderiv ℝ N₀.row z)) N₀.openDomain
    contDiffOn_const (N₀.rowSmooth.prodMk derivativeSmooth) inside v J
    (weighted_jet_constant stem Z v J) pairPaid
  exact weighted_jet_pair (frozen_mean_jet N₀ stem) N₀.frame N₀.openDomain
    (frozen_mean_jet_smooth N₀ stem) N₀.frameSmooth inside v J rawPaid framePrice



/-- The early joint Gaussian fee becomes a spatial fee through the
actual row, derivative row and ambient frame of the chosen chart.
The fixed angular displacement and stem are charged at order zero;
the positive spatial orders use their actual constant derivatives. -/
theorem jointPhysicalGaussianRaw_from_spatial_jet
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (θ:NativeMarkSource r cell.d)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R R₁ S price:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (x:Model) (hx:x∈Z) (rawIn:frozen_mean_jet N₀ stem x∈O)
    (guard:(frozen_mean_jet N₀ stem x,cell.sectionPoint (frozen_mean_jet N₀ stem x)+θ)∈cell.guard)
    (outerPrice:∀ k≤J,‖iteratedFDeriv ℝ k (jointPhysicalGaussianRaw tensor metric basis src cell)
      (θ,frozen_mean_host N₀ stem x)‖≤price) (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun z=>jointPhysicalGaussianRaw tensor metric basis src cell (θ,frozen_mean_host N₀ stem z)) x‖≤
      (J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max ‖θ‖ (max (max ‖stem‖ (max R R₁)) S))^J := by
  let U:Set (NativeMarkSource r cell.d × JHost):=
    {p | p.2.1∈O ∧ (p.2.1,cell.sectionPoint p.2.1+p.1)∈cell.guard}
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain tensor metric basis src cell
    positive L μ og rg O opened onto bought
  let host:=fun z:Model=>(θ,frozen_mean_host N₀ stem z)
  have smooth:ContDiffOn ℝ ∞ host N₀.domain:=
    contDiffOn_const.prodMk (frozen_mean_host_smooth N₀ stem)
  have hostPrice:WeightedJetBound J v Z host
      (max ‖θ‖ (max (max ‖stem‖ (max R R₁)) S)):=
    weighted_jet_pair (fun _:Model=>θ) (frozen_mean_host N₀ stem) N₀.openDomain
      contDiffOn_const (frozen_mean_host_smooth N₀ stem) inside v J
      (weighted_jet_constant θ Z v J)
      (frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPrice jetPrice framePrice)
  exact weighted_spatial_operator_comp_price host (jointPhysicalGaussianRaw tensor metric basis src cell)
    N₀.openDomain openU smooth smoothU x (inside hx) hx ⟨rawIn,guard⟩
    v J _ price hostPrice outerPrice k hk



/-- Material width is a separate variable. The full original Gaussian
host depends on the angle and spatial point through exactly these two
maps, and is independent of that width coordinate. -/
def frozen_mean_joint_host {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (a:ℝ)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) (p:Θ×(ℝ×Model)) :
    NativeMarkSource r cell.d × JHost :=
  (a • project p.1,frozen_mean_host N₀ stem p.2.2)

theorem frozen_mean_joint_host_smooth {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (a:ℝ)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) :
    ContDiffOn ℝ ∞ (frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      {p:Θ×(ℝ×Model) | p.2.2∈N₀.domain} := by
  have angle:ContDiff ℝ ∞ (fun p:Θ×(ℝ×Model)=>a • project p.1):=
    (project.contDiff.comp contDiff_fst).const_smul a
  exact angle.contDiffOn.prodMk
    ((frozen_mean_host_smooth N₀ stem).comp (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun _ h=>h))

/-- Both angle and observer derivatives are taken before evaluating a
particular mark. The constant price uses the original angular radius
and the actual full row, derivative-row and frame prices. -/
theorem frozen_mean_joint_host_weighted {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d) (radius a angularBound:ℝ)
    (ha:a∈Icc 0 radius) (hangular:0≤angularBound)
    (Kθ:Set Θ) (angleBound:∀ θ∈Kθ,‖θ‖≤angularBound)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) {R R₁ S:ℝ}
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈Kθ ∧ p.2.2∈Z}
      (frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      (max (radius*‖project‖*max angularBound 1) (max (max ‖stem‖ (max R R₁)) S)) := by
  let domain:Set (Θ×(ℝ×Model)) := {p | p.2.2∈N₀.domain}
  let K:Set (Θ×(ℝ×Model)) := {p | p.1∈Kθ ∧ p.2.2∈Z}
  let spatial:(Θ×(ℝ×Model))→L[ℝ]Model :=
    (ContinuousLinearMap.snd ℝ ℝ Model).comp (ContinuousLinearMap.snd ℝ Θ (ℝ×Model))
  have spatialNorm:‖spatial‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro p
    change ‖p.2.2‖≤1*‖p‖
    rw [one_mul]
    exact (le_max_right ‖p.2.1‖ ‖p.2.2‖).trans
      (le_max_right ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖))
  have inDomain:K⊆domain:=fun _ hp=>inside hp.2
  have op:IsOpen domain:=N₀.openDomain.preimage spatial.continuous
  have nativePrice:=frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPrice jetPrice framePrice
  have lifted:=weighted_jet_precompose_contraction (K:=K) spatial spatialNorm (frozen_mean_host N₀ stem)
    N₀.openDomain (frozen_mean_host_smooth N₀ stem) inside (fun _ hp=>hp.2) v J nativePrice
  let angular:(Θ×(ℝ×Model))→L[ℝ]NativeMarkSource r cell.d :=
    a • project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))
  let angularPrice:=radius*‖project‖*max angularBound 1
  have hr:0≤radius:=ha.1.trans ha.2
  have pricePos:0≤angularPrice:=by dsimp only [angularPrice];positivity
  have projectNorm:‖project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖≤‖project‖:=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.norm_fst_le ℝ Θ (ℝ×Model)) (norm_nonneg project))
  have normAngular:‖angular‖≤angularPrice:=by
    calc ‖angular‖=a*‖project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖:=by
           change ‖a • project.comp (ContinuousLinearMap.fst ℝ Θ (ℝ×Model))‖=_
           rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
         _≤radius*‖project‖:=mul_le_mul ha.2 projectNorm (norm_nonneg _) hr
         _≤angularPrice:=by
           simpa only [angularPrice,mul_one] using
             mul_le_mul_of_nonneg_left (le_max_right angularBound 1) (mul_nonneg hr (norm_nonneg project))
  have value (p:Θ×(ℝ×Model)) (hp:p∈K) : ‖angular p‖≤angularPrice:=by
    calc ‖angular p‖=a*‖project p.1‖:=by
           change ‖a • project p.1‖=_
           rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
         _≤a*(‖project‖*angularBound):=
           mul_le_mul_of_nonneg_left ((project.le_opNorm p.1).trans
             (mul_le_mul_of_nonneg_left (angleBound p.1 hp.1) (norm_nonneg project))) ha.1
         _≤radius*(‖project‖*angularBound):=
           mul_le_mul_of_nonneg_right ha.2 (mul_nonneg (norm_nonneg project) hangular)
         _≤angularPrice:=by
           dsimp only [angularPrice]
           rw [←mul_assoc]
           exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hr (norm_nonneg project))
  have anglePrice:WeightedJetBound J v K angular angularPrice:=by
    simpa only [max_self] using
      weighted_jet_linear_map angular K v small J angularPrice angularPrice pricePos value normAngular
  have smoothLift:ContDiffOn ℝ ∞ (frozen_mean_host N₀ stem ∘ spatial) domain:=
    (frozen_mean_host_smooth N₀ stem).comp spatial.contDiff.contDiffOn (fun _ h=>h)
  exact weighted_jet_pair angular (frozen_mean_host N₀ stem ∘ spatial) op
    angular.contDiff.contDiffOn smoothLift inDomain v J anglePrice lifted


/-- The full joint parameter estimate of the actual Gaussian family.
Both the angular and spatial derivatives are priced before the width
coordinate is evaluated, using the original paid angular guard. -/
theorem jointPhysicalGaussianRaw_from_joint_jet {Θ:Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (O:Set JRaw) (opened:IsOpen O) (onto:∀ w∈O,Surjective w.2.1)
    (bought:∀ w∈O,cell.works tensor metric basis src μ L w)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (project:Θ→L[ℝ]NativeMarkSource r cell.d)
    (radius a angularBound:ℝ) (ha:a∈Icc 0 radius) (hangular:0≤angularBound)
    (Kθ:Set Θ) (angleBound:∀ θ∈Kθ,‖θ‖≤angularBound)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1)
    (J:ℕ) {R R₁ S price:ℝ} (hprice:0≤price)
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (jetPrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (rawIn:∀ z∈Z,frozen_mean_jet N₀ stem z∈O)
    (guard:∀ θ∈Kθ,∀ z∈Z,
      (frozen_mean_jet N₀ stem z,cell.sectionPoint (frozen_mean_jet N₀ stem z)+a • project θ)∈cell.guard)
    (outerPrice:∀ θ∈Kθ,∀ z∈Z,∀ k≤J,
      ‖iteratedFDeriv ℝ k (jointPhysicalGaussianRaw tensor metric basis src cell)
        (a • project θ,frozen_mean_host N₀ stem z)‖≤price) :
    WeightedJetBound J v {p:Θ×(ℝ×Model) | p.1∈Kθ ∧ p.2.2∈Z}
      (jointPhysicalGaussianRaw tensor metric basis src cell ∘
        frozen_mean_joint_host (cell:=cell) N₀ stem a project)
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (radius*‖project‖*max angularBound 1)
          (max (max ‖stem‖ (max R R₁)) S))^J) := by
  let host:=frozen_mean_joint_host (cell:=cell) N₀ stem a project
  let domain:Set (Θ×(ℝ×Model)) := {p | p.2.2∈N₀.domain}
  have op:IsOpen domain:=N₀.openDomain.preimage (continuous_snd.comp continuous_snd)
  have smooth:ContDiffOn ℝ ∞ host domain:=frozen_mean_joint_host_smooth (cell:=cell) N₀ stem a project
  have hostPrice:=frozen_mean_joint_host_weighted (cell:=cell) N₀ stem project radius a angularBound
    ha hangular Kθ angleBound inside v small J rowPrice jetPrice framePrice
  obtain ⟨openU,smoothU⟩:=jointPhysicalGaussianRaw_smooth_domain tensor metric basis src cell
    positive L μ og rg O opened onto bought
  have budgetPos:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk p hp
  exact weighted_spatial_operator_comp_price host (jointPhysicalGaussianRaw tensor metric basis src cell)
    op openU smooth smoothU p (inside hp.2) hp ⟨rawIn p.2.2 hp.2,guard p.1 hp.1 p.2.2 hp.2⟩
    v J _ price hostPrice (fun l hl=>outerPrice p.1 hp.1 p.2.2 hp.2 l hl) k hk


/-- The full spatial host contains the frozen stem, actual row, actual
row derivative and actual normal frame. The one-width derivative loss
is retained instead of identifying parameter jets with spatial jets. -/
theorem frozen_mean_host_weighted_jets (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain) (v:{t:ℝ // 0<t}) (J:ℕ) {R S:ℝ}
    (rowPrice:WeightedJetBound (J+1) v Z N₀.row R)
    (framePrice:WeightedJetBound J v Z N₀.frame S) :
    WeightedJetBound J v Z (frozen_mean_host N₀ stem)
      (max (max ‖stem‖ (max R (R/(v:ℝ)))) S) := by
  have rowPaid:WeightedJetBound J v Z N₀.row R :=
    ⟨rowPrice.1,fun k hk=>rowPrice.2 k (hk.trans (Nat.le_succ J))⟩
  exact frozen_mean_host_weighted_of_jet N₀ stem inside v J rowPaid
    (weighted_jet_fderiv N₀.row Z v J rowPrice) framePrice

/-- The complete actual physical column receives the chain-rule cost.
Smoothness of the outer Haar integral is proved from the original paid
cell; spatial derivatives come from the actual host's separate budget. -/
theorem jointPhysicalHaarColumn_weighted_spatial_price
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    (x:Model) (hx:x∈N₀.domain) {Z:Set Model} (observed:x∈Z)
    (within:frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (hostPrice price:ℝ)
    (hostJets:WeightedJetBound J v Z (frozen_mean_host N₀ stem) hostPrice)
    (columnJets:∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price)
    (k:ℕ) (hk:k≤J) :
    (v:ℝ)^k*‖iteratedFDeriv ℝ k
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z)) x‖≤
        (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*hostPrice)^J := by
  have smooth:=jointPhysicalHaarColumn_smooth tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought
  exact weighted_spatial_operator_comp_price (frozen_mean_host N₀ stem)
    (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
    N₀.openDomain opened (frozen_mean_host_smooth N₀ stem) smooth x hx observed within
    v J hostPrice price hostJets columnJets k hk



/-- Consume the complete row and frame budgets in the actual complete
Haar column. All orders use the same original cell, law, angular scale,
stem and observation set. -/
theorem jointPhysicalHaarColumn_from_spatial_row_frame
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain)
    (within:∀ x∈Z,frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R S price:ℝ) (hprice:0≤price)
    (rowPrice:WeightedJetBound (J+1) v Z N₀.row R)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (columnJets:∀ x∈Z,∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price) :
    WeightedJetBound J v Z
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (max ‖stem‖ (max R (R/(v:ℝ)))) S)^J) := by
  have hostPrice:=frozen_mean_host_weighted_jets N₀ stem inside v J rowPrice framePrice
  have nonneg:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  exact jointPhysicalHaarColumn_weighted_spatial_price tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought N₀ stem x (inside hx)
    hx (within x hx) v J _ price hostPrice (columnJets x hx) k hk


/-- Apply the actual complete-column chain rule after the row,
derivative row and frame have each been paid at the same scale. -/
theorem jointPhysicalHaarColumn_from_spatial_jet
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ z∈O,Surjective z.1.2.1)
    (bought:∀ z∈O,cell.works tensor metric basis src μ L z.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A)
    {Z:Set Model} (inside:Z⊆N₀.domain)
    (within:∀ x∈Z,frozen_mean_host N₀ stem x∈O)
    (v:{t:ℝ // 0<t}) (J:ℕ) (R R₁ S price:ℝ) (hprice:0≤price)
    (rowPrice:WeightedJetBound J v Z N₀.row R)
    (derivativePrice:WeightedJetBound J v Z (fderiv ℝ N₀.row) R₁)
    (framePrice:WeightedJetBound J v Z N₀.frame S)
    (columnJets:∀ x∈Z,∀ l≤J,‖iteratedFDeriv ℝ l
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ)
      (frozen_mean_host N₀ stem x)‖≤price) :
    WeightedJetBound J v Z
      (fun z=>jointPhysicalHaarColumn tensor metric basis src cell a L μ
        (frozen_mean_host N₀ stem z))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (max ‖stem‖ (max R R₁)) S)^J) := by
  have hostPrice:=frozen_mean_host_weighted_of_jet N₀ stem inside v J
    rowPrice derivativePrice framePrice
  have nonneg:=hostPrice.1
  refine ⟨by positivity,?_⟩
  intro k hk x hx
  exact jointPhysicalHaarColumn_weighted_spatial_price tensor metric basis src cell
    positive a ha small L compact μ O opened og rg sur bought N₀ stem x (inside hx)
    hx (within x hx) v J _ price hostPrice (columnJets x hx) k hk



/-- The frozen anchor does not contribute to the spatial oscillation.
All three actual variable fields remain in the same full host. -/
theorem frozen_mean_host_sub_norm_le
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (y₀ z:Model) {η:ℝ}
    (nonneg:0≤η) (row:‖N₀.row z-N₀.row y₀‖≤η)
    (derivative:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frame:‖N₀.frame z-N₀.frame y₀‖≤η) :
    ‖frozen_mean_host N₀ stem z-frozen_mean_host N₀ stem y₀‖≤η := by
  change max (max ‖stem-stem‖
    (max ‖N₀.row z-N₀.row y₀‖ ‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖))
    ‖N₀.frame z-N₀.frame y₀‖≤η
  rw [sub_self,norm_zero]
  exact max_le (max_le nonneg (max_le row derivative)) frame

/-- Use the paid joint first derivative on the actual convex host box.
Small changes of the original row, its derivative and the full normal
frame give small changes of the complete original Haar covector. -/
theorem jointPhysicalHaarColumn_frozen_oscillation
    (positive:∀ u:Fibre,u≠0→0<metric u u)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (O:Set JHost) (opened:IsOpen O) (convex:Convex ℝ O)
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (sur:∀ u∈O,Surjective u.1.2.1)
    (bought:∀ u∈O,cell.works tensor metric basis src μ L u.1)
    (N₀:NormalMeanChart Fibre h F e σ) (stem:A) (y₀ z:Model)
    (atBase:frozen_mean_host N₀ stem y₀∈O)
    (atPoint:frozen_mean_host N₀ stem z∈O)
    {η price:ℝ} (hη:0≤η) (hprice:0≤price)
    (row:‖N₀.row z-N₀.row y₀‖≤η)
    (derivative:‖fderiv ℝ N₀.row z-fderiv ℝ N₀.row y₀‖≤η)
    (frame:‖N₀.frame z-N₀.frame y₀‖≤η)
    (paid:∀ u∈O,‖iteratedFDeriv ℝ 1
      (jointPhysicalHaarColumn tensor metric basis src cell a L μ) u‖≤price) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (frozen_mean_host N₀ stem z)-
      jointPhysicalHaarColumn tensor metric basis src cell a L μ (frozen_mean_host N₀ stem y₀)‖≤
        price*η := by
  let column:=jointPhysicalHaarColumn tensor metric basis src cell a L μ
  have regular:ContDiffOn ℝ ∞ column O :=
    jointPhysicalHaarColumn_smooth tensor metric basis src cell positive a ha small
      L compact μ O opened og rg sur bought
  have derivativePrice (u:JHost) (hu:u∈O) : ‖fderiv ℝ column u‖≤price := by
    simpa only [norm_iteratedFDeriv_one] using paid u hu
  have actual:=convex.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu=>(regular.contDiffAt (opened.mem_nhds hu)).differentiableAt (by simp))
    derivativePrice atBase atPoint
  exact actual.trans (mul_le_mul_of_nonneg_left
    (frozen_mean_host_sub_norm_le N₀ stem y₀ z hη row derivative frame) hprice)


/-- The bare stress covector is quadratic in the original angular
covector. Its bound contains no normal-frame gain and no held strength. -/
theorem mixedStressCovector_norm_le (ξ u:StrongDual ℝ Model) :
    ‖mixedStressCovector tensor ξ u‖≤
      ‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖*‖u‖ := by
  let contract:=contractionKernelCovectorOperator tensor.toLinearMap
  change ‖ξ.comp (contract u)‖≤‖contract‖*‖ξ‖*‖u‖
  calc
    ‖ξ.comp (contract u)‖≤‖ξ‖*‖contract u‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖ξ‖*(‖contract‖*‖u‖):=
      mul_le_mul_of_nonneg_left (contract.le_opNorm u) (norm_nonneg _)
    _=‖contract‖*‖ξ‖*‖u‖:=by ring

def bareAngularStressPrice (amplitude:ℝ) : ℝ :=
  1+‖contractionKernelCovectorOperator tensor.toLinearMap‖*amplitude^2

theorem bareAngularStressPrice_pos (amplitude:ℝ) :
    0<bareAngularStressPrice tensor amplitude := by
  dsimp only [bareAngularStressPrice]
  positivity

/-- A paid zeroth Gaussian-frequency bound supplies one early bare
stress price for all of the original angular points. -/
theorem mixedStressCovector_price (amplitude:ℝ) (ξ:StrongDual ℝ Model)
    (bound:‖ξ‖≤amplitude) :
    ‖mixedStressCovector tensor ξ ξ‖≤bareAngularStressPrice tensor amplitude := by
  calc
    ‖mixedStressCovector tensor ξ ξ‖≤
        ‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖*‖ξ‖:=
      mixedStressCovector_norm_le tensor ξ ξ
    _=‖contractionKernelCovectorOperator tensor.toLinearMap‖*‖ξ‖^2:=by ring
    _≤‖contractionKernelCovectorOperator tensor.toLinearMap‖*amplitude^2:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (ContinuousLinearMap.opNorm_nonneg (contractionKernelCovectorOperator tensor.toLinearMap))
    _≤bareAngularStressPrice tensor amplitude:=by
      dsimp only [bareAngularStressPrice]
      linarith

/-- Separate the original positive Gaussian and ground weight from its
bare angular covector, without changing the selected material column. -/
theorem jointPhysicalHaarIntegrand_factor (a:ℝ) (p:NativeMarkSource r cell.d × JHost) :
    let pt:=(p.2.1,cell.sectionPoint p.2.1+a • p.1)
    let ξ:=src.chart (1,cell.angle pt)
    jointPhysicalHaarIntegrand tensor metric basis src cell a p=
      jointHaarWeight tensor metric basis src cell a p • mixedStressCovector tensor ξ ξ := rfl

/-- Nonnegativity of the actual weight needs no uniform lower singular
value of the frame. Positivity can be purchased after held is chosen. -/
theorem jointHaarWeight_nonnegative
    (a:ℝ) (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    {w:JRaw} (bought:cell.works tensor metric basis src μ L w)
    (t:NativeMarkSource r cell.d) (within:(w,cell.sectionPoint w+a • t)∈cell.guard)
    (frame:JFrame) :
    0≤jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  let pt:=(w,cell.sectionPoint w+a • t)
  let ξ:=src.chart (1,cell.angle pt)
  let H:=markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have physical:=(bought.2.2.2.2.2.2.2.2.2.2.2.1 pt within).1
  have definite:=markHessianForm_definite (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1
  have mass:0<nativeGaussianMass H:=nativeGaussianMass_pos _ definite
  change 0≤nativeGaussianMass H*(1/2:ℝ)*
    (‖jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt 0)‖^2+
      ‖jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt 1)‖^2)
  exact mul_nonneg (mul_nonneg mass.le (by norm_num)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Continuity and integrability are for the same original law on its
original compact body and the same complete covector integrand. -/
theorem jointPhysicalHaarColumn_integrable
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) :
    Integrable (fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame)))
      (compactMaterialHaar L μ) := by
  letI : CompactSpace L:=isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure (compactMaterialHaar L μ):=(compactMaterialHaar_spec L μ compact).1
  have continuous:Continuous
      (fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have work:=bought
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
    have within:=(fiber a ha small).1 t.property
    have atPoint:=(jointHaarWeight_paid tensor metric basis src cell positive a L μ og rg
      t.val within onto bought frame).2.1
    let lifted:L→NativeMarkSource r cell.d × JHost:=fun θ=>(θ.val,(w,frame))
    have liftCont:Continuous lifted:=continuous_subtype_val.prodMk continuous_const
    exact ContinuousAt.comp (f := lifted) (x := t) atPoint liftCont.continuousAt
  rw [←integrableOn_univ]
  exact continuous.continuousOn.integrableOn_compact isCompact_univ

/-- Compare the norm of the complete original Haar column with its own
positive reading. The common ground weight cancels in this relative
estimate, so its constant is fixed before held and before any lower
bound on that weight. -/
theorem jointPhysicalHaarColumn_self_price
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) (q:Fibre) {radius bound:ℝ} (radiusPos:0<radius) (boundNonneg:0≤bound)
    (angular:∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
      ‖mixedStressCovector tensor ξ ξ‖≤bound ∧ radius≤mixedStressCovector tensor ξ ξ q) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖≤
      (bound/radius)*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  let ν:=compactMaterialHaar L μ
  let field:=fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))
  have integrable:Integrable field ν:=
    jointPhysicalHaarColumn_integrable tensor metric basis src cell positive a ha small
      L compact μ og rg onto bought frame
  have compare (t:L) : ‖field t‖≤(bound/radius)*(field t q) := by
    let pt:=(w,cell.sectionPoint w+a • t.val)
    let ξ:=src.chart (1,cell.angle pt)
    let weight:=jointHaarWeight tensor metric basis src cell a (t.val,(w,frame))
    let covector:=mixedStressCovector tensor ξ ξ
    have work:=bought
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
    have weightNonneg:0≤weight:=
      jointHaarWeight_nonnegative tensor metric basis src cell a L μ bought
        t.val ((fiber a ha small).1 t.property) frame
    have bounds:‖covector‖≤bound ∧ radius≤covector q:=angular t.val t.property
    calc
      ‖field t‖=weight*‖covector‖:=by
        change ‖weight • covector‖=_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg weightNonneg]
      _≤weight*bound:=mul_le_mul_of_nonneg_left bounds.1 weightNonneg
      _=(bound/radius)*(weight*radius):=by field_simp [radiusPos.ne'] <;> ring
      _≤(bound/radius)*(weight*covector q):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bounds.2 weightNonneg)
          (div_nonneg boundNonneg radiusPos.le)
      _=(bound/radius)*(field t q):=rfl
  have scalarIntegrable:Integrable (fun t:L=>(bound/radius)*(field t q)) ν:=
    ((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp integrable).const_mul _
  calc
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖=
        ‖∫ t,field t ∂ν‖:=rfl
    _≤∫ t,‖field t‖ ∂ν:=norm_integral_le_integral_norm _
    _≤∫ t,(bound/radius)*(field t q) ∂ν:=integral_mono integrable.norm scalarIntegrable compare
    _=(bound/radius)*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q:=by
      change (∫ t,(bound/radius)*(field t q) ∂ν)=(bound/radius)*((∫ t,field t ∂ν) q)
      rw [integral_const_mul,ContinuousLinearMap.integral_apply integrable]

/-- The same relative column estimate can be bought directly from the
early frequency bound of the original Gaussian template. -/
theorem jointPhysicalHaarColumn_self_price_of_frequency
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (a:ℝ) (ha:0<a) (small:a≤cell.scale)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure]
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w)
    (frame:JFrame) (q:Fibre) {radius amplitude:ℝ} (radiusPos:0<radius)
    (angular:∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
      ‖ξ‖≤amplitude ∧ radius≤mixedStressCovector tensor ξ ξ q) :
    ‖jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame)‖≤
      (bareAngularStressPrice tensor amplitude/radius)*
        jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  apply jointPhysicalHaarColumn_self_price tensor metric basis src cell positive a ha small
    L compact μ og rg onto bought frame q radiusPos (bareAngularStressPrice_pos tensor amplitude).le
  intro t ht
  exact ⟨mixedStressCovector_price tensor amplitude _ (angular t ht).1,(angular t ht).2⟩


/-- The original right covector in the complete frame coordinates,
before applying the actual physical frame. -/
def jointPhysicalRightLift (C:Fibre→L[ℝ]JOut)
    (ξ u:StrongDual ℝ Model) : JOut :=
  (InnerProductSpace.toDual ℝ JOut).symm
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u))

theorem jointPhysicalGround_eq_lift (C:Fibre→L[ℝ]JOut) (frame:JFrame)
    (ξ u:StrongDual ℝ Model) :
    jointPhysicalGround tensor metric C frame ξ u=
      frame (jointPhysicalRightLift tensor metric C ξ u) := rfl

/-- Only the two actual Gaussian grounds need survive. The ordinary
part of the complete frame may be singular in this limiting test. -/
theorem jointHaarWeight_pos_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (a:ℝ) (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    {w:JRaw} (bought:cell.works tensor metric basis src μ L w)
    (t:NativeMarkSource r cell.d) (within:(w,cell.sectionPoint w+a • t)∈cell.guard)
    (W:JOut→L[ℝ]WeakSpace) (frame:JFrame)
    (preserves:∀ v:JOut,‖W v‖≤‖frame v‖)
    (seen:∃ i:Fin 2,let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    0<jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  let pt:=(w,cell.sectionPoint w+a • t)
  let ξ:=src.chart (1,cell.angle pt)
  let ground:=fun i:Fin 2=>jointPhysicalGround tensor metric w.2.1 frame ξ (cell.right pt i)
  let H:=markHessianForm (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have physical:=(bought.2.2.2.2.2.2.2.2.2.2.2.1 pt within).1
  have definite:=markHessianForm_definite (cell.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ)
    physical.2.2.1 physical.2.2.2.2.1
  have mass:0<nativeGaussianMass H:=nativeGaussianMass_pos _ definite
  obtain ⟨i,visible⟩:=seen
  have speed:0<‖ground i‖:=
    (norm_pos_iff.mpr visible).trans_le
      (preserves (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i)))
  have energy:0<‖ground 0‖^2+‖ground 1‖^2:=by
    have square:0<‖ground i‖^2:=pow_pos speed 2
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at square <;> nlinarith only [square,sq_nonneg ‖ground 0‖,sq_nonneg ‖ground 1‖]
  change 0<nativeGaussianMass H*(1/2:ℝ)*(‖ground 0‖^2+‖ground 1‖^2)
  exact mul_pos (mul_pos mass (by norm_num)) energy

/-- Compactness is taken over the genuine weak-preserving frame family.
The positive fee is chosen before every frame and every held strength;
no inverse lower bound for the ordinary coordinates is present. -/
theorem compact_joint_signed_weight_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ frameBound:ℝ) (small:ρ≤cell.scale)
    (H:Set JRaw) (kH:IsCompact H) (onto:∀ w∈H,Surjective w.2.1)
    (bought:∀ w∈H,cell.works tensor metric basis src μ L w)
    (W:JOut→L[ℝ]WeakSpace)
    (seen:∀ w∈H,∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    ∃ lam₀>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ frame:JFrame,‖frame‖≤frameBound →
      (∀ v:JOut,‖W v‖≤‖frame v‖) →
      lam₀≤jointHaarWeight tensor metric basis src cell a (t,(w,frame)) := by
  classical
  let Θ:=NativeMarkSource r cell.d
  let offsets:Set Θ:=(fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ×ˢL)
  have ko:IsCompact offsets:=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let frames:Set JFrame:={frame|‖frame‖≤frameBound ∧ ∀ v:JOut,‖W v‖≤‖frame v‖}
  let V:=offsets×ˢ(H×ˢframes)
  have kv:IsCompact V:=ko.prod (kH.prod (compact_projection_preserving_frames W frameBound))
  let weight:=jointHaarWeight tensor metric basis src cell 1
  have atV (z:Θ×JHost) (hz:z∈V) : ContinuousAt weight z ∧ 0<weight z:=by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    have work:=bought z.2.1 hz.2.1
    have hit:(z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)∈cell.guard:=by
      rw [one_smul,←off]
      change (z.2.1,cell.sectionPoint z.2.1+a • t)∈cell.guard
      by_cases zero:a=0
      · simpa only [zero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm zero)) (ha.2.trans small)).1 ht
    have continuous:ContinuousAt weight z:=
      (jointHaarWeight_paid tensor metric basis src cell positive 1 L μ og rg
        z.1 hit (onto _ hz.2.1) work z.2.2).1
    have visible:∃ i:Fin 2,
        let pt:=(z.2.1,cell.sectionPoint z.2.1+(1:ℝ) • z.1)
        let ξ:=src.chart (1,cell.angle pt)
        W (jointPhysicalRightLift tensor metric z.2.1.2.1 ξ (cell.right pt i))≠0:=by
      simpa only [one_smul,←off] using seen z.2.1 hz.2.1 a ha t ht
    exact ⟨continuous,jointHaarWeight_pos_of_projected_right tensor metric basis src cell
      1 L μ work z.1 hit W z.2.2 hz.2.2.2 visible⟩
  obtain ⟨lam₀,hlam,lower⟩:∃ lam₀>0,∀ z∈V,lam₀≤weight z:=by
    by_cases nonempty:V.Nonempty
    · obtain ⟨z,hz,minimal⟩:=kv.exists_isMinOn nonempty
        (fun p hp=>(atV p hp).1.continuousWithinAt)
      exact ⟨weight z,(atV z hz).2,fun _ hp=>minimal hp⟩
    · exact ⟨1,zero_lt_one,fun z hz=>False.elim (nonempty ⟨z,hz⟩)⟩
  refine ⟨lam₀,hlam,?_⟩
  intro a ha t ht w hw frame bound preserved
  have member:(a • t,(w,frame))∈V:=⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw,bound,preserved⟩
  simpa only [weight,jointHaarWeight,one_smul] using lower _ member

/-- The original Haar column keeps a common strictly positive reading
throughout the purchased raw tube. Its price is independent of the
later ordinary contraction because the same selected right lift is
already seen by the unchanged weak projection. -/
theorem jointPhysicalHaarColumn_signed_tube_of_projected_right {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d)) [μ.IsAddHaarMeasure] (mass:0<μ L)
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ frameBound:ℝ) (hρ:0<ρ) (small:ρ≤cell.scale)
    (B V:Set JRaw) (kB:IsCompact B) (inside:V⊆B) (onto:∀ v∈B,Surjective v.2.1)
    (bought:∀ v∈V,∀ w:JRaw,dist w v≤ρ→cell.works tensor metric basis src μ L w)
    (W:JOut→L[ℝ]WeakSpace)
    (seen:∀ v∈V,∀ w:JRaw,dist w v≤ρ→∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0) :
    ∃ δ₀>0,δ₀≤ρ ∧ ∃ floor>0,∀ v∈V,∀ w:JRaw,dist w v≤δ₀ →
      ∀ frame:JFrame,‖frame‖≤frameBound →
      (∀ u:JOut,‖W u‖≤‖frame u‖) → ∀ a,0<a→a≤ρ→∀ q:Fibre,∀ sg:ℝ,
      (∀ t∈L,let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t))
        ρ≤sg*mixedStressCovector tensor ξ ξ q) →
      floor≤sg*jointPhysicalHaarColumn tensor metric basis src cell a L μ (w,frame) q := by
  classical
  obtain ⟨δ₀,hd,below,H,kH,contained,raw⟩:=
    compact_signed_raw_tube ρ hρ B V kB inside onto
  have works (w:JRaw) (hw:w∈H) : cell.works tensor metric basis src μ L w:=by
    obtain ⟨v,hv,close⟩:=(raw w hw).2
    exact bought v hv w close.le
  have visibility (w:JRaw) (hw:w∈H) :
      ∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      let pt:=(w,cell.sectionPoint w+a • t)
      let ξ:=src.chart (1,cell.angle pt)
      W (jointPhysicalRightLift tensor metric w.2.1 ξ (cell.right pt i))≠0:=by
    obtain ⟨v,hv,close⟩:=(raw w hw).2
    exact seen v hv w close.le
  obtain ⟨lam₀,hlam,priced⟩:=compact_joint_signed_weight_of_projected_right
    tensor metric basis src cell positive L compact μ og rg ρ frameBound small H kH
      (fun w hw=>(raw w hw).1) works W visibility
  let ν:=compactMaterialHaar L μ
  letI : CompactSpace L:=isCompact_iff_compactSpace.mp compact
  letI : IsFiniteMeasure ν:=(compactMaterialHaar_spec L μ compact).1
  have nonzero:0<ν univ:=original_body_mass μ L compact mass
  have massPositive:0<ν.real univ:=ENNReal.toReal_pos nonzero.ne' (measure_ne_top ν univ)
  refine ⟨δ₀,hd,below,lam₀*ρ*ν.real univ,mul_pos (mul_pos hlam hρ) massPositive,?_⟩
  intro v hv w close frame upper preserved a ha smallScale q sg signed
  have member:=contained v hv w close
  let field:=fun t:L=>jointPhysicalHaarIntegrand tensor metric basis src cell a (t.val,(w,frame))
  have integrable:Integrable field ν:=
    jointPhysicalHaarColumn_integrable tensor metric basis src cell positive a ha
      (smallScale.trans small) L compact μ og rg (raw w member).1 (works w member) frame
  have compare (t:L) : lam₀*ρ≤sg*field t q:=by
    let ξ:=src.chart (1,cell.angle (w,cell.sectionPoint w+a • t.val))
    let weight:=jointHaarWeight tensor metric basis src cell a (t.val,(w,frame))
    have lower:lam₀≤weight:=priced a ⟨ha.le,smallScale⟩ t t.property w member frame upper preserved
    have test:ρ≤sg*mixedStressCovector tensor ξ ξ q:=signed t t.property
    calc
      lam₀*ρ≤weight*(sg*mixedStressCovector tensor ξ ξ q):=
        mul_le_mul lower test hρ.le (hlam.le.trans lower)
      _=sg*field t q:=by
        change _=sg*(weight*mixedStressCovector tensor ξ ξ q)
        ring
  have integral:=integral_mono (integrable_const (lam₀*ρ))
    (((ContinuousLinearMap.apply ℝ ℝ q).integrable_comp integrable).const_mul sg) compare
  change lam₀*ρ*ν.real univ≤sg*(∫ t,field t ∂ν) q
  rw [ContinuousLinearMap.integral_apply integrable,←integral_const_mul]
  simpa only [integral_const,smul_eq_mul,mul_comm (ν.real univ) (lam₀*ρ),ContinuousLinearMap.apply_apply] using integral


/-- Both original right lifts, read at the actual displaced angular
point, before the physical frame is applied. -/
def jointPhysicalRightPair (p:NativeMarkSource r cell.d×JRaw) : Fin 2→JOut :=
  let pt:=(p.2,cell.sectionPoint p.2+p.1)
  let ξ:=src.chart (1,cell.angle pt)
  fun i=>jointPhysicalRightLift tensor metric p.2.2.1 ξ (cell.right pt i)

theorem jointPhysicalRightPair_continuousAt
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    {w:JRaw} (t:NativeMarkSource r cell.d)
    (within:(w,cell.sectionPoint w+t)∈cell.guard)
    (onto:Surjective w.2.1) (bought:cell.works tensor metric basis src μ L w) :
    ContinuousAt (jointPhysicalRightPair tensor metric basis src cell) (t,w) := by
  let Θ:=NativeMarkSource r cell.d
  let p:Θ×JRaw:=(t,w)
  let pt:Θ×JRaw→JRaw×Θ:=fun x=>(x.2,cell.sectionPoint x.2+x.1)
  let ξ:=fun x:Θ×JRaw=>src.chart (1,cell.angle (pt x))
  have hsec:ContDiffAt ℝ ∞ (fun x:Θ×JRaw=>cell.sectionPoint x.2) p:=
    bought.2.1.comp p contDiff_snd.contDiffAt
  have joint:ContDiffAt ℝ ∞ pt p:=
    contDiff_snd.contDiffAt.prodMk (hsec.add contDiff_fst.contDiffAt)
  have face:ContDiffAt ℝ ∞ ξ p:=
    src.chart.contDiff.contDiffAt.comp p
      (contDiffAt_const.prodMk ((rg.2.2.2.contDiffAt (og.mem_nhds within)).comp p joint))
  have row:ContDiff ℝ ∞ (fun x:Θ×JRaw=>x.2.2.1):=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have inverse:=(metricRowRightInverse_smooth metric positive w.2.1 onto).comp p row.contDiffAt
  have each (i:Fin 2) :
      ContDiffAt ℝ ∞ (fun x:Θ×JRaw=>jointPhysicalRightPair tensor metric basis src cell x i) p:=by
    have right:=((rg.1 i).contDiffAt (og.mem_nhds within)).comp p joint
    have mixed:=face.clm_comp
      ((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp p right)
    let sharp:=(InnerProductSpace.toDual ℝ JOut).symm.toContinuousLinearEquiv
    exact sharp.toContinuousLinearMap.contDiff.contDiffAt.comp p (mixed.clm_comp inverse)
  exact (contDiffAt_pi.mpr each).continuousAt

/-- A moving weak read is allowed, including the actual orthogonal
output coordinate change. The compact minimum is taken before any
physical frame is supplied. Only the two selected grounds are priced. -/
theorem compact_joint_projected_ground_energy {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (positive:∀ v:Fibre,v≠0→0<metric v v)
    (L:Set (NativeMarkSource r cell.d)) (compact:IsCompact L)
    (μ:Measure (NativeMarkSource r cell.d))
    (og:IsOpen cell.guard) (rg:cell.smoothOnGuard)
    (ρ:ℝ) (small:ρ≤cell.scale)
    (H:Set JRaw) (kH:IsCompact H) (onto:∀ w∈H,Surjective w.2.1)
    (bought:∀ w∈H,cell.works tensor metric basis src μ L w)
    (W:JRaw→JOut→L[ℝ]WeakSpace) (continuous:ContinuousOn W H)
    (seen:∀ w∈H,∀ a∈Icc 0 ρ,∀ t∈L,∃ i:Fin 2,
      W w (jointPhysicalRightPair tensor metric basis src cell (a • t,w) i)≠0) :
    ∃ energy>0,∀ a∈Icc 0 ρ,∀ t∈L,∀ w∈H,∀ frame:JFrame,
      (∀ u:JOut,‖W w u‖≤‖frame u‖) →
      let raw:=jointPhysicalGaussianRaw tensor metric basis src cell (a • t,(w,frame))
      energy≤‖raw.2.2.2.1‖^2+‖raw.2.2.2.2‖^2 := by
  classical
  let Θ:=NativeMarkSource r cell.d
  let offsets:Set Θ:=(fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ×ˢL)
  let K:=offsets×ˢH
  let pair:=jointPhysicalRightPair tensor metric basis src cell
  let value:=fun z:Θ×JRaw=>‖W z.2 (pair z 0)‖^2+‖W z.2 (pair z 1)‖^2
  have ko:IsCompact offsets:=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  have kK:IsCompact K:=ko.prod kH
  have pairContinuous:ContinuousOn pair K:=by
    intro z hz
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    have work:=bought z.2 hz.2
    have within:(z.2,cell.sectionPoint z.2+z.1)∈cell.guard:=by
      rw [←off]
      by_cases zero:a=0
      · simpa only [zero,zero_smul,add_zero] using work.1
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩:=work
        exact (fiber a (lt_of_le_of_ne ha.1 (Ne.symm zero)) (ha.2.trans small)).1 ht
    exact (jointPhysicalRightPair_continuousAt tensor metric basis src cell positive L μ
      og rg z.1 within (onto z.2 hz.2) work).continuousWithinAt
  have weakContinuous:ContinuousOn (fun z:Θ×JRaw=>W z.2) K:=
    continuous.comp continuous_snd.continuousOn (fun _ hz=>hz.2)
  have valueContinuous:ContinuousOn value K:=by
    have first:=weakContinuous.clm_apply ((continuousOn_pi.mp pairContinuous) 0)
    have second:=weakContinuous.clm_apply ((continuousOn_pi.mp pairContinuous) 1)
    exact (first.norm.pow 2).add (second.norm.pow 2)
  have positiveValue (z:Θ×JRaw) (hz:z∈K) : 0<value z:=by
    obtain ⟨⟨a,t⟩,⟨ha,ht⟩,off⟩:=hz.1
    obtain ⟨i,visible⟩:=seen z.2 hz.2 a ha t ht
    have normPositive:0<‖W z.2 (pair z i)‖:=by
      apply norm_pos_iff.mpr
      rw [show z = (a • t, z.2) from Prod.ext off.symm rfl]; exact visible
    have square:0<‖W z.2 (pair z i)‖^2:=pow_pos normPositive 2
    dsimp only [value]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at square <;> nlinarith only
      [square,sq_nonneg ‖W z.2 (pair z 0)‖,sq_nonneg ‖W z.2 (pair z 1)‖]
  obtain ⟨energy,energyPos,lower⟩:∃ energy>0,∀ z∈K,energy≤value z:=by
    by_cases nonempty:K.Nonempty
    · obtain ⟨z,hz,minimal⟩:=kK.exists_isMinOn nonempty valueContinuous
      exact ⟨value z,positiveValue z hz,fun _ hp=>minimal hp⟩
    · exact ⟨1,zero_lt_one,fun z hz=>False.elim (nonempty ⟨z,hz⟩)⟩
  refine ⟨energy,energyPos,?_⟩
  intro a ha t ht w hw frame preserved
  have member:(a • t,w)∈K:=⟨⟨(a,t),⟨ha,ht⟩,rfl⟩,hw⟩
  have first:‖W w (pair (a • t,w) 0)‖^2≤‖frame (pair (a • t,w) 0)‖^2:=
    pow_le_pow_left₀ (norm_nonneg _) (preserved _) 2
  have second:‖W w (pair (a • t,w) 1)‖^2≤‖frame (pair (a • t,w) 1)‖^2:=
    pow_le_pow_left₀ (norm_nonneg _) (preserved _) 2
  exact (lower _ member).trans (add_le_add first second)


/-- A nonzero named weak covector is still detected by the unchanged
part of the original terminal multiplier. This uses the actual weak
slot names rather than independence of the full output covectors. -/
theorem terminalNonordinaryProjection_sees_named_weak {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁))
    (visible:nativeWeakOutputRead names covector≠0) :
    terminalNonordinaryProjection frame
      ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)≠0 := by
  classical
  intro vanished
  apply visible
  ext i
  let slot:=names.symm (.inr (.inr i))
  let vector:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector
  have coordinate:=terminalNonordinaryProjection_coordinate frame vector slot
  rw [vanished,inner_zero_right,if_neg (kinds i),mul_one] at coordinate
  change covector (EuclideanSpace.basisFun (Fin q₁) ℝ slot)=0
  calc
    covector (EuclideanSpace.basisFun (Fin q₁) ℝ slot)=
        inner ℝ vector (EuclideanSpace.basisFun (Fin q₁) ℝ slot):=
      (InnerProductSpace.toDual_symm_apply).symm
    _=inner ℝ (EuclideanSpace.basisFun (Fin q₁) ℝ slot) vector:=real_inner_comm _ _
    _=0:=coordinate.symm

theorem jointPhysicalRightLift_seen_by_terminal {n₁ p₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ h)
    (names:Fin h≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (C:Fibre→L[ℝ]JOut) (ξ u:StrongDual ℝ Model)
    (visible:nativeWeakOutputRead names (metricRowCoefficient metric C (mixedStressCovector tensor ξ u))≠0) :
    terminalNonordinaryProjection frame (jointPhysicalRightLift tensor metric C ξ u)≠0 :=
  terminalNonordinaryProjection_sees_named_weak frame names kinds
    (metricRowCoefficient metric C (mixedStressCovector tensor ξ u)) visible


/-- A quantitative read of one of the two actual right covectors gives
the original Gaussian pair energy with no loss. The physical frame
only has to dominate this very read. -/
theorem jointPhysicalGaussianRaw_ground_energy_of_weak_read {WeakSpace:Type*}
    [NormedAddCommGroup WeakSpace] [NormedSpace ℝ WeakSpace]
    (p:NativeMarkSource r cell.d×JHost) (weak:StrongDual ℝ JOut→L[ℝ]WeakSpace)
    {radius:ℝ} (nonnegative:0≤radius)
    (seen:let pt:=(p.2.1,cell.sectionPoint p.2.1+p.1)
      let ξ:=src.chart (1,cell.angle pt)
      radius≤‖weak (metricRowCoefficient metric p.2.1.2.1
        (mixedStressCovector tensor ξ (cell.right pt 0)))‖)
    (preserved:∀ covector:StrongDual ℝ JOut,
      ‖weak covector‖≤‖p.2.2 ((InnerProductSpace.toDual ℝ JOut).symm covector)‖) :
    let raw:=jointPhysicalGaussianRaw tensor metric basis src cell p
    radius^2≤‖raw.2.2.2.1‖^2+‖raw.2.2.2.2‖^2 := by
  let raw:=jointPhysicalGaussianRaw tensor metric basis src cell p
  have speed:radius≤‖raw.2.2.2.1‖:=seen.trans (preserved _)
  have square:radius^2≤‖raw.2.2.2.1‖^2:=pow_le_pow_left₀ nonnegative speed 2
  exact square.trans (le_add_of_nonneg_right (sq_nonneg _))


/-- The named weak read has norm at most the preserved terminal part.
There is no factor equal to the number of weak slots. -/
theorem nativeWeakOutputRead_norm_le_terminal_projection {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁)) :
    ‖nativeWeakOutputRead names covector‖≤
      ‖terminalNonordinaryProjection frame
        ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)‖ := by
  classical
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let basis₁:=EuclideanSpace.basisFun (Fin q₁) ℝ
  let slot:=names.symm (.inr (.inr i))
  let vector:=(InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector
  have coordinate:=terminalNonordinaryProjection_coordinate frame vector slot
  rw [if_neg (kinds i),mul_one] at coordinate
  have same:covector (basis₁ slot)=inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector):=by
    calc
      covector (basis₁ slot)=inner ℝ vector (basis₁ slot):=
        (InnerProductSpace.toDual_symm_apply).symm
      _=inner ℝ (basis₁ slot) vector:=real_inner_comm _ _
      _=inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector):=coordinate.symm
  change ‖covector (basis₁ slot)‖≤‖terminalNonordinaryProjection frame vector‖
  rw [same]
  calc
    ‖inner ℝ (basis₁ slot) (terminalNonordinaryProjection frame vector)‖≤
      ‖basis₁ slot‖*‖terminalNonordinaryProjection frame vector‖:=norm_inner_le_norm _ _
    _=‖terminalNonordinaryProjection frame vector‖:=by rw [basis₁.norm_eq_one,one_mul]

theorem nativeWeakOutputRead_norm_le_of_projection {n₁ p₁ q₁ paid weak:ℕ}
    (frame:Installation.TerminalShapeBudget.OldFrame n₁ p₁ q₁)
    (names:Fin q₁≃Fin paid⊕(Unit⊕Fin weak))
    (kinds:∀ i:Fin weak,frame.kind (names.symm (.inr (.inr i)))≠.ordinary)
    (physical:CriticalEmbedding.E q₁→L[ℝ]CriticalEmbedding.E p₁)
    (preserved:∀ v:CriticalEmbedding.E q₁,
      ‖terminalNonordinaryProjection frame v‖≤‖physical v‖)
    (covector:StrongDual ℝ (CriticalEmbedding.E q₁)) :
    ‖nativeWeakOutputRead names covector‖≤
      ‖physical ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E q₁)).symm covector)‖ :=
  (nativeWeakOutputRead_norm_le_terminal_projection frame names kinds covector).trans (preserved _)

end JointMarkedMean

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
