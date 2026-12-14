import CriticalEmbedding.Coefficients.NativeElectedKernelPencil
import CriticalEmbedding.Coefficients.NativeNominalPacketPrices
import CriticalEmbedding.Coefficients.NativeRegularMaterialRank
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.Coefficients.NativeElectedTransposeRead

/-! Named rows of the free material packet.  The packet is evaluated at a
single physical mark. Its chart expression on the entire stress space gives
both the kernel identity and the surjectivity of the same ordered rows. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Module
open scoped Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)
local notation "Paid₀" => EuclideanSpace ℝ (Fin («D».beforePulse+1))
local notation "Obs₀" => (Paid₀×Amb)
local notation "RowCoord" => StressCoordinateModel n
local notation "Val₀" => ((RowCoord →L[ℝ] Paid₀)×(RowCoord →L[ℝ] Amb))
local notation "Φ" => masterSlowMap (fundedTorusAxis n) raw

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "free₀" => freeMaterialPacket b «D» raw z m ρ sf θ d ds ε δ C code
  weight bounded materialRad baseField spray parameter c
local notation "join₀" => joinPacketOperators (P₀:=Paid₀) (W₀:=Amb)
  (chartMaterialStressFrame j b c).symm.toContinuousLinearMap
local notation "Ω₀" => (chart₀).target ×ˢ (univ : Set (Vel×ℝ))

local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "Hold" => originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "packetDerivative₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation:max "cols₀" t:arg x:arg => (fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)
local notation "held₀" => nativeIntegerHeldChart b c «D» raw z m ρ θ d ds δ C code ε
local notation "res₀" => rotatedChartResidual «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀

/-- Take the derivative in the angular slot with both the chart
coordinate and pulse held fixed. Only the speed is changed from chart
to intrinsic coordinates. -/
private theorem free_angular_read {U A V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (packet : U × A × ℝ → V)
    (read : V →L[ℝ] ℝ) (u : U) (a : A) (t : ℝ) {chartSpeed actualSpeed : A}
    (atPoint : DifferentiableAt ℝ packet (u,a,t)) (same : chartSpeed=actualSpeed) :
    HasDerivAt (fun s : ℝ => read (packet (u,a+s • actualSpeed,t)))
      (read (fderiv ℝ packet (u,a,t) (0,chartSpeed,0))) 0 := by
  subst actualSpeed
  let path := fun s : ℝ => (u,a+s • chartSpeed,t)
  have tangent : HasDerivAt (fun s : ℝ => a+s • chartSpeed) chartSpeed 0 := by
    have line := ((hasDerivAt_id (0:ℝ)).smul_const chartSpeed).const_add a
    rw [one_smul] at line
    exact line
  have through : HasDerivAt path (0,chartSpeed,0) 0 :=
    (hasDerivAt_const (0:ℝ) u).prodMk (tangent.prodMk (hasDerivAt_const (0:ℝ) t))
  have ds : HasFDerivAt packet (fderiv ℝ packet (u,a,t)) (path 0) := by
    rw [show path 0=(u,a,t) by simp [path]]
    exact atPoint.hasFDerivAt
  exact read.hasFDerivAt.comp_hasDerivAt 0 (ds.comp_hasDerivAt 0 through)

private theorem named_rows_onto_of_eq {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {row named : U →L[ℝ] V} (same : row = named)
    (full : Surjective named) : Surjective row := by
  subst row
  exact full

/-- In the free packet only the held scalar slot needs the chart inverse.
The Fourier rows do not depend on the auxiliary last chart coordinate. -/
private theorem free_packet_at_mark (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ) :
    free₀ (chart₀ x,a,t) =
      (held₀ (chart₀ x,a,(pulseMark x t).val),res₀ (time₀ t) b c (chart₀ x,a,0)) := by
  apply Prod.ext
  · exact congrArg (fun u : M => held₀ (chart₀ x,a,(pulseMark u t).val)) ((chart₀).left_inv hx)
  · rfl

private theorem held_nominal_value (x : M) (hx : x∈(chart₀).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) (y : RowCoord) :
    held₀ (chart₀ x,a,(pulseMark x t).val) y =
      (EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm
        (Hold (x,(fun i => (a i : Real.Angle)),pulseMark x t)
          (originalStressFrame (I:=IM) b c x hx y)) := by
  ext i
  exact nativeIntegerHeldChart_original (I:=IM) b c «D» raw z m ρ θ d ds δ C code ε
    hf solved x hx a (pulseMark x t) y i

/-- The nominal value evaluates the elected held and Fourier operators
on the same original tensor at a free angle and pulse phase. -/
theorem nominalPacketShape_original (x : M) (hx : x∈(chart₀).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) (Q : Fibre) :
    let T := (originalChartTensorEquiv j hx).symm Q
    let φ := fun i => (a i : Real.Angle)
    let G := Hold (x,φ,pulseMark x t)
    let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
    C₀ (chart₀ x,a,t) Q=((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G T),(R T).val) := by
  intro T φ G R
  let y := (chartMaterialStressFrame j b c).symm Q
  have co : T=originalStressFrame (I:=IM) b c x hx y := chartMaterialStressFrame_inverse j b hx Q
  let read : Old x → Obs₀ :=
    fun U => ((EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm (G U),(R U).val)
  have packet := free_packet_at_mark b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c x hx a t
  have held := held_nominal_value b «D» raw z m ρ θ d ds ε δ C code weight bounded c
    x hx hf solved a t y
  have residual := rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code ord₄
    materialRad baseField spray decode₀ (time₀ t) b c hf x hx a 0 y
  exact (congrArg (fun rows : Val₀ => join₀ rows Q) packet).trans
    ((congrArg₂ Prod.mk held residual).trans (congrArg read co.symm))

/-- The complete nominal row in the chosen frame agrees on *all* stresses
with the chart transport of the physical paid and Fourier rows at this mark.
The equality is fixed before one tests a kernel vector or a target value. -/
theorem nominalPacketShape_named_rows (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    let φ : Angles := fun i => (a i:Real.Angle)
    let mark := (x,φ,pulseMark x t)
    let G := (Hold mark).toLinearMap
    let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun k => ((cols₀ t x) k).toLinearMap) φ
    (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx (packetStratumRows labels frame G R) := by
  intro φ mark G R
  apply ContinuousLinearMap.ext
  intro v
  let Q := (originalChartTensorEquiv j hx).symm v
  have value := nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx hf solved a t v
  exact (congrArg (completeObservationMap labels (Nrm x) frame) value).trans
    (completeObservationMap_on_packet labels (Nrm x) frame G R Q)

/-- At the original fixed point, differentiating the scalar evaluation
touches only the angular slot of the free packet. -/
private theorem nominal_scalar_velocity (x : M) (hx : x∈(chart₀).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h→ℝ) (Q : Fibre) (v : Model) :
    let tangent := (chart_tangent_equiv hx).choose.symm v
    let speed := mvfderiv IM Φ x tangent
    HasDerivAt (fun s : ℝ => chartOutputCovector e
      (completeObservationMap names (Nrm x) frame (C₀ (chart₀ x,a+s • speed,t) Q)))
      (chartOutputCovector e (completeObservationMap names (Nrm x) frame
        (packetDerivative₀ (chart₀ x,a,t) v Q))) 0 := by
  intro tangent speed
  let at₀ := (chart₀ x,a,t)
  let reader := (chartOutputCovector e).comp (completeObservationMap names (Nrm x) frame)
  let evaluate : Val₀ →L[ℝ] ℝ := reader.comp ((ContinuousLinearMap.apply ℝ Obs₀ Q).comp join₀)
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have inΩ : at₀∈Ω₀ := ⟨(chart₀).map_source hx,mem_univ _⟩
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have base := (ss.contDiffAt (oo.mem_nhds inΩ)).differentiableAt (by simp)
  exact free_angular_read free₀ evaluate (chart₀ x) a t base
    (masterSpeed_in_chart «D» raw hf c x hx v)

/-- The scalar path is the physical named packet, evaluated at the
same tensor along the torus line, even when a phase crosses the cut. -/
private theorem nominal_scalar_on_torus_line (x : M) (hx : x∈(chart₀).source)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h→ℝ) (Q : Fibre)
    (speed : Vel) (s : ℝ) :
    let φ := fun i => (a i : Real.Angle)
    let T := (originalChartTensorEquiv j hx).symm Q
    let rows (angle : Angles) := packetStratumRows names frame (Hold (x,angle,pulseMark x t)).toLinearMap
      (originalFourierResidual (I:=IM) «D» raw z sf ds x (fun i => ((cols₀ t x) i).toLinearMap) angle)
    chartOutputCovector e (completeObservationMap names (Nrm x) frame
      (C₀ (chart₀ x,a+s • speed,t) Q)) =
      ∑ i,e i*rows (torusLine (n:=n) φ speed s) T i := by
  intro φ T rows
  let u := a+s • speed
  have angle : (fun i => ((u i:ℝ):Real.Angle))=torusLine (n:=n) φ speed s :=
    funext fun i => Real.Angle.coe_add _ _
  have atRows := nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx u t hf solved names frame
  have exactRows := atRows.trans (congrArg (fun θ₀ => chartNamedShape j hx (rows θ₀)) angle)
  exact (congrArg (fun F : Fibre →L[ℝ] CriticalEmbedding.E h => chartOutputCovector e (F Q)) exactRows).trans
    (chartOutputCovector_apply e (chartNamedShape j hx (rows (torusLine (n:=n) φ speed s)) Q))

/-- The full nominal derivative reads the exact angular speed covector
at every free mark. Its equality holds for every physical output row. -/
theorem nominalPacketDerivative_original (x : M) (hx : x∈(chart₀).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (a : Vel) (t : ℝ) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h→ℝ) (Q : Fibre) (v : Model) :
    let at₀ := (chart₀ x,a,t)
    let φ := fun i => (a i : Real.Angle)
    let T := (originalChartTensorEquiv j hx).symm Q
    let tangent := (chart_tangent_equiv hx).choose.symm v
    chartOutputCovector e (completeObservationMap names (Nrm x) frame (packetDerivative₀ at₀ v Q)) =
      physicalFastCovector «D» raw z sf d ds δ C code x T φ (cols₀ t x) names frame e tangent := by
  intro at₀ φ T tangent
  let speed := mvfderiv IM Φ x tangent
  have derAt := nominal_scalar_velocity b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx smooth hf hd hsf hds solved a t names frame e Q v
  have realLine := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord₄
    x (pulseMark x t) tangent φ T (cols₀ t x) names frame e
  refine derAt.unique (realLine.congr_of_eventuallyEq ?_)
  filter_upwards with s
  exact nominal_scalar_on_torus_line b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx hf solved a t names frame e Q speed s

/-- The full output in arbitrary orthonormal normal coordinates vanishes
exactly on the original physical stress kernel. This also identifies
kernels for stresses other than the one used to choose a sampling cell. -/
theorem nominalPacketShape_named_kernel (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) (v : Fibre) :
    let φ : Angles := fun i => (a i:Real.Angle)
    let mark := (x,φ,pulseMark x t)
    (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) v=0 ↔
      (originalChartTensorEquiv j hx).symm v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
        materialRad baseField (materialRawDecode parameter) mark := by
  intro φ mark
  let Q := (originalChartTensorEquiv j hx).symm v
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun k => ((cols₀ t x) k).toLinearMap) φ
  let named := packetStratumRows labels frame G R
  have kg : named.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
      (materialRawDecode parameter) mark :=
    (packetStratumRows_ker labels frame G R).trans
      (electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
        (materialPulseInterval 4).2.1 spray (materialRawDecode parameter) (fun z₀ => pulseMark z₀ t) x φ)
  have same : (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx named :=
    nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels frame
  rw [same,←kg]
  change (EuclideanSpace.equiv (Fin h) ℝ).symm (named Q)=0 ↔ named Q=0
  exact map_eq_zero_iff _ (EuclideanSpace.equiv (Fin h) ℝ).symm.injective

/-- The regular physical rotation and its patch dimensions make the whole
nominal row onto, in every actual normal frame and row ordering.
No Gaussian sampling menu or auxiliary stress metric is used. -/
theorem nominalPacketShape_surjective_of_regular
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    Surjective ((completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t))) := by
  let φ : Angles := fun i => (a i:Real.Angle)
  let mark := (x,φ,pulseMark x t)
  let G := (Hold mark).toLinearMap
  let R := originalFourierResidual «D» raw z sf ds x (fun l => ((cols₀ t x) l).toLinearMap) φ
  let named := packetStratumRows labels frame G R
  have full : Surjective named :=
    OriginalRegularSignedGroupRotation.packet_rows_onto (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
      (b:=b) (f:=f) (imm:=imm) (q:=parameter) (radius:=materialRad) (B:=baseField)
      (materialPulseInterval 4).2.1 spray
      regular (fun u => pulseMark u t) x φ labels frame
  have same : (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx named :=
    nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels frame
  exact named_rows_onto_of_eq same (chartNamedShape_onto j hx named full)

#print axioms nominalPacketShape_original
#print axioms nominalPacketDerivative_original
#print axioms nominalPacketShape_named_rows
#print axioms nominalPacketShape_named_kernel
#print axioms nominalPacketShape_surjective_of_regular

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
