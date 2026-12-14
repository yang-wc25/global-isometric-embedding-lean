import CriticalEmbedding.Coefficients.NativeOriginalMovingOrdinary
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport

/-! Continue the precise two right columns and the precise two left
stress columns of a reference angular curve. Both transported frames
agree with the prior functions on the complete reference time germ. -/

noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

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
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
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

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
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
      let Q := fun i => (MarkTensor y.1 h imm) (P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 h imm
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
theorem MaterialKernelPatch.original_moving_rows_of_reference_of_schur
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (time : T) (ψ : T → K) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (onto : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u+(ψ time:Cov))))
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u+(ψ t:Cov)
      let right := (rightAt (MarkForms c) (MarkCmp c hc imm) ξ).map (MarkCot c hc).toLinearMap
      let Q := fun i => (MarkTensor c hc imm) ((MarkRiesz c hc imm).symm (l t i))
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) t) ∧ (∀ i,(MarkCot c hc) (r t i)∈right) ∧
        ∀ i η,packetPolarRow (n := n) (M := M) (sprayMark ord (μ c.2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l := by
  let C₀ := MarkCmp c hc imm
  let riesz := MarkRiesz c hc imm
  let ξ (t : T) := u+(ψ t:Cov)
  obtain ⟨A,sA,center,read,_⟩ := P.fixed_value_direction_field b width spray c.1 c.2 hc imm hf hflag hsite
  have normal : Surjective ((rankQNormalBlock (A c (ξ time))).comp ((A c).comp K.subtypeL)) := by
    rw [center]
    exact (original_schur_normal_onto_iff_rectangular (MarkForms c) C₀ K (ξ time)).mpr onto
  have eval (p : ChartParam) (h : p∈P.rawSource) (χ v : Cov) (z : LeftSpace c hc imm) :
      ⟪z,A p χ v⟫_ℝ = packetPolarRow (n := n) (M := M) (sprayMark ord (μ p.2)).1
        ((MarkCot p h) χ) ((MarkCot p h) v)
        ((MarkTensor p h imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z))).val := by
    let Q := P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z)
    have pair := originalOpeningRiesz_pair (MarkForms c) C₀ (riesz.symm z) (A p χ v)
    rw [show originalOpeningRiesz (MarkForms c) C₀ (riesz.symm z)=z from riesz.apply_symm_apply z] at pair
    rw [pair,(read p.1 p.2 h χ).2]
    exact (P.ordinary_pencil_read b p.1 p.2 h imm Q χ v).trans
      (congrArg (packetPolarRow (n := n) (M := M) (μ p.2).1.1 ((MarkCot p h) χ) ((MarkCot p h) v))
        (P.ordinary_native_stress_eq_intrinsic b p h imm Q).symm)
  refine transport_original_presented_rows (Y := fun p : ChartParam => TangentSpace IM (μ p.2).1.1 →L[ℝ] ℝ)
    A P.rawSource P.raw_submersion.1 c hc sA K u time ψ r l normal
    (fun p h χ => rightAt (MarkForms p) (MarkCmp p h imm) χ) (fun p h => MarkCot p h)
    (fun p h χ η z => packetPolarRow (n := n) (M := M) (μ p.2).1.1 ((MarkCot p h) χ) η
      ((MarkTensor p h imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z))).val)
    (fun p h χ => (read p.1 p.2 h χ).1) eval ?_
  simpa only [P.varyingStressEquiv_self] using ref

/-- The original interface for callers with a square pencil. -/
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
        ∀ i η,packetPolarRow (n := n) (M := M) (sprayMark ord (μ c.2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l := by
  exact P.original_moving_rows_of_reference_of_schur b width spray c hc imm hf hflag hsite
    K u time ψ r l onto ref

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "AtCot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

/-- For every angular radius, keep the newly transported rows, the
full projective chart and the old spectral eigenvalues at the very same
positive opening and time. The right and left frames on the reference
slice agree as functions of both reference variables. -/
theorem MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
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
        let chart := (originalAngularChart pivot u gauge).trans (AtCot w hx).toContinuousLinearEquiv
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
  obtain ⟨angular,physical⟩ := field.1
  obtain ⟨_,_,_,_,_,_,_,regular⟩ := physical
  refine ⟨angular.1,angular.2,field.2,
    P.original_moving_rows_of_reference_of_schur b width spray w.1 hx imm hf hflag hsite Tang u y ψ r l regular ?_⟩
  filter_upwards [show ∀ᶠ t in 𝓝 y,t∈Metric.ball ((0,0):ℝ×ℝ) rad from loc] with t ht
  obtain ⟨sψ,sr,sl,hr,hl⟩ := rows.2 t ht
  refine ⟨sψ,sr,sl,hr,?_⟩
  intro i η
  let Q := (MarkRiesz w.1 hx imm).symm (l t i)
  exact (congrArg (packetPolarRow (n := n) (M := M) (μ w.1.2).1.1
    ((AtCot w hx) (u+(ψ t:Cov))) η)
      (P.ordinary_native_stress_eq_intrinsic b w.1 hx imm Q)).trans (hl i η)

end Program

end MaterialPatchProofs

#print axioms MaterialKernelPatch.original_moving_rows_of_reference_of_schur
#print axioms MaterialKernelPatch.original_moving_rows_of_reference
#print axioms MaterialKernelPatch.RawSignedProgram.original_row_reserve_of_winning_group

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
