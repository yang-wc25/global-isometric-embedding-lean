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
  have original : free₀ (chart₀ x,a,t) =
      (held₀ (chart₀ x,a,(pulseMark x t).val),res₀ (time₀ t) b c (chart₀ x,a,0)) := by
    apply Prod.ext
    · change held₀ (chart₀ x,a,(pulseMark ((chart₀).symm (chart₀ x)) t).val)=_
      rw [(chart₀).left_inv hx]
    · simp only [freeMaterialPacket,rotatedChartResidual]
      apply Finset.sum_congr rfl
      intro l _
      rfl
  change join₀ (free₀ (chart₀ x,a,t)) Q=_
  rw [original,co]
  apply Prod.ext
  · ext i
    exact nativeIntegerHeldChart_original (I:=IM) b c «D» raw z m ρ θ d ds δ C code ε hf solved x hx a (pulseMark x t) y i
  · exact rotatedChartResidual_original «D» raw z m ρ sf θ d ds ε δ C code ord₄ materialRad baseField spray decode₀
      (time₀ t) b c hf x hx a 0 y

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
  let ω := fderiv ℝ (Φ ∘ (chart₀).symm) (chart₀ x) v
  let arc := fun h : ℝ => a+h • ω
  let ins := fun a' : Vel => (chart₀ x,a',t)
  let reader := (chartOutputCovector e).comp (completeObservationMap names (Nrm x) frame)
  let evaluate : Val₀ →L[ℝ] ℝ := reader.comp ((ContinuousLinearMap.apply ℝ Obs₀ Q).comp join₀)
  have ss := freeMaterialPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight bounded materialRad
    baseField spray parameter c smooth hf hd hsf hds solved
  have inΩ : at₀∈Ω₀ := ⟨(chart₀).map_source hx,mem_univ _⟩
  have oo : IsOpen Ω₀ := (isOpen_extChartAt_target (I:=IM) c).prod isOpen_univ
  have base := (ss.contDiffAt (oo.mem_nhds inΩ)).differentiableAt (by simp)
  have vins := (hasFDerivAt_const (𝕜:=ℝ) a (chart₀ x)).prodMk
    ((hasFDerivAt_id (𝕜:=ℝ) a).prodMk (hasFDerivAt_const (𝕜:=ℝ) a t))
  have derivative := evaluate.hasFDerivAt.comp a (base.hasFDerivAt.comp a vins)
  have ds₀ : HasDerivAt arc ω 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ω).const_add a
  have zero : arc 0=a := by simp [arc]
  have derAt : HasDerivAt (fun h : ℝ => evaluate (free₀ (ins (arc h))))
      (chartOutputCovector e (completeObservationMap names (Nrm x) frame (packetDerivative₀ at₀ v Q))) 0 := by
    let J := (ContinuousLinearMap.inr ℝ Model (Vel×ℝ)).comp (ContinuousLinearMap.inl ℝ Vel ℝ)
    have vd : HasFDerivAt (fun y : Vel => evaluate (free₀ (ins y)))
        (evaluate.comp ((fderiv ℝ free₀ at₀).comp J)) (arc 0) := by
      rw [zero]
      exact derivative
    exact vd.comp_hasDerivAt 0 ds₀
  apply derAt.unique
  have true₀ := physicalFastCovector_hasDerivAt «D» raw z m ρ sf θ d ds ε δ C code hf ord₄
    x (pulseMark x t) tangent φ T (cols₀ t x) names frame e
  apply true₀.congr_of_eventuallyEq
  filter_upwards with h
  have angle : (fun i => (((arc h) i:ℝ):Real.Angle))=torusLine φ ω h :=
    funext fun i => Real.Angle.coe_add _ _
  have read := nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x hx hf solved (arc h) t Q
  change chartOutputCovector e (completeObservationMap names (Nrm x) frame (C₀ (chart₀ x,arc h,t) Q))=_
  rw [read,angle,completeObservationMap_on_packet,chartOutputCovector_apply,
    show ω=mvfderiv IM Φ x tangent from masterSpeed_in_chart «D» raw hf c x hx v] <;> rfl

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
    OriginalRegularSignedGroupRotation.packet_rows_onto (materialPulseInterval 4).2.1 spray
      regular (fun u => pulseMark u t) x φ labels frame
  have same : (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) =
      chartNamedShape j hx named :=
    nominalPacketShape_named_rows b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx a t hf solved labels frame
  rw [same]
  exact chartNamedShape_onto j hx named full

#print axioms nominalPacketShape_original
#print axioms nominalPacketDerivative_original
#print axioms nominalPacketShape_named_rows
#print axioms nominalPacketShape_named_kernel
#print axioms nominalPacketShape_surjective_of_regular

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
