import CriticalEmbedding.Coefficients.NativeNominalWeakGroup
import CriticalEmbedding.Coefficients.NativeNominalUnitShell
import CriticalEmbedding.Coefficients.NativeClosedGaussianChartPrices

/-! # Sampling the same physical stress in a late normal frame

The two signs act on the same compact shell. A selected local room fixes
the program, group and kernel coordinate. Conversion from the total-space
coordinate retains this tensor and the original physical pulse. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped Classical ContDiff BigOperators InnerProductSpace Topology ComplexOrder Matrix.Norms.Elementwise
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

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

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
local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "Arr" => FourColumnFamily n Amb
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I:=IM) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) «D» raw z m ρ θ d ds δ C code ε

open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ


open Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open CriticalEmbedding.ThirdBatch06
attribute [local instance] formAddGroup
set_option linter.unusedSectionVars false

variable (seed : UnitReferenceSeed (E:=CriticalEmbedding.E n) f)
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
variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation "packetDerivative₀" => nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j

local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "time₀" t => (fun x : M => freePacketTime weight bounded (x,t))
local notation "decode₀" => materialRawDecode (n:=n) parameter
local notation:max "cols₀" t:arg x:arg => (fun l => SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code
  ord₄ materialRad baseField spray decode₀ (time₀ t) l x)
local notation "Par" => Parameter
local notation "width₄" => (materialPulseInterval 4).2.1
local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField

-- Eliminate the raw parameter before bringing the physical fiber into scope.
private theorem sample_selected_lift {A U V Z₁ : Type*} {D₀ : Set (A × U)}
    (mark : D₀ × V → Z₁) (foot : Z₁ → A)
    (same : ∀ w,foot (mark w)=w.1.val.1) (K : Set ((A × U) × V))
    (p : A) (y : Z₁) (atP : foot y=p)
    (hit : ∃ w : D₀ × V,(w.1.val,w.2)∈K ∧ mark w=y) :
    ∃ u : U,∃ hp : (p,u)∈D₀,∃ ξ : V,((p,u),ξ)∈K ∧ mark (⟨(p,u),hp⟩,ξ)=y := by
  obtain ⟨⟨⟨⟨p₀,u⟩,hp⟩,ξ⟩,within,exactMark⟩ := hit
  have eq : p₀=p :=
    (same (⟨(p₀,u),hp⟩,ξ)).symm.trans ((congrArg foot exactMark).trans atP)
  subst p₀
  exact ⟨u,hp,ξ,within,exactMark⟩

private theorem sampling_at_same_stress (x : M) (hx : x∈(chart₀).source)
    (σᵢ σ₀ : Old x) (same : σᵢ=σ₀) (test : M → Fibre → Prop)
    (success : test x (originalChartTensorEquiv j hx σ₀)) :
    test ((chart₀).symm (chart₀ x))
      (nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x σᵢ)) := by
  rw [same,(chart₀).left_inv hx,nominalStressCoordinate_at b c j hx σ₀]
  exact success

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  materialPencilRead
  MaterialKernelPatch.RawSignedProgram.terminalGroupTarget physicalCubicTarget

/-- At every point of the compact charted shell the elected signed
Gaussian room represents the *same* original stress. The chosen sign's
left/right groups supply the installed nominal jet on the entire output.
The physical stress satisfies the kernel equation for that very shape. -/
theorem FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_at_frame
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
      let fr := completeObservationMap labels (Nrm x) frame
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords shape der w.2 sign := by
  intro c A D₁ w hw
  obtain ⟨y,hy,rawEq,foot,a,t,ha,ht,angle,pulse,rfl⟩ := hw
  obtain ⟨count,O,funded,cover⟩ := menu
  have around : y.val.1∈Metric.closedBall parameter r := by
    rw [rawEq]
    exact Metric.mem_closedBall_self hr
  obtain ⟨k,inO⟩ := cover y hy around
  obtain ⟨_,low,high,cost,hlow,_,_,room⟩ := funded k
  refine Exists.elim room (fun μ data_1 => ?_)
  refine Exists.elim data_1 (fun P data_2 => ?_)
  refine Exists.elim data_2 (fun a₀ data_3 => ?_)
  refine Exists.elim data_3 (fun ha₀ data_4 => ?_)
  refine Exists.elim data_4 (fun onto data_5 => ?_)
  refine Exists.elim data_5 (fun τ₀ data_6 => ?_)
  refine Exists.elim data_6 (fun plane data_7 => ?_)
  refine Exists.elim data_7 (fun pivot data_8 => ?_)
  have dim := data_8.1
  refine Exists.elim data_8.2 (fun F data_10 => ?_)
  refine Exists.elim data_10 (fun L data_11 => ?_)
  refine Exists.elim data_11 (fun group data_12 => ?_)
  refine Exists.elim data_12 (fun v data_13 => ?_)
  refine Exists.elim data_13 (fun K data => ?_)
  have sub := data.2.1
  have core := data.2.2.1
  have hit := data.2.2.2.2.2.2
  obtain ⟨u,hp,ξ,within,exactMark⟩ := sample_selected_lift
    (P.movingStressMarkMap b old a₀ ha₀ imm) (fun y : MovingMark => y.val.1)
    (fun _ => rfl) K parameter y rawEq (hit y inO)
  subst y
  let x := (μ u).1.1
  have hx : x∈(extChartAt IM c).source := inside i foot
  have ae : (fun k => (a k:Real.Angle))=(μ u).2 := angle
  have pt : sprayPulse (materialPulseLower 4) (materialPulseUpper 4) ord₄ (μ u).1.2=pulseMark x t := pulse.symm
  let lift := P.varyingStressEquiv b old a₀ ha₀ parameter u hp imm ((cubicKernelCoordinatesEquiv _).symm ξ)
  let σ₀ := (P.nativeStressAtMark b parameter u hp imm lift).val
  let σᵢ := (P.intrinsicStressAtMark b parameter u hp imm lift).val
  have sameTensor : σᵢ=σ₀ :=
    (P.nativeStressAtMark_eq_tensor b parameter u hp imm lift).trans
      (P.heldTensor_eq_native_at_mark b (parameter,u) hp imm lift)
  let z₀ : Host₀ := ((extChartAt IM c) x,a,t)
  let test (x' : M) (Q : Fibre) : Prop :=
    ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x',
      let fr := completeObservationMap labels (Nrm x') frame
      (fr.comp (A z₀)) Q=0 ∧ InstalledWeakCubicSuccess labels j metric coords (fr.comp (A z₀))
        ((ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ z₀)) Q sign
  change test ((extChartAt IM c).symm ((extChartAt IM c) x))
    (nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x σᵢ))
  refine sampling_at_same_stress b c j x hx σᵢ σ₀ sameTensor test ?_
  intro frame
  have ans := MaterialKernelPatch.RawSignedProgram.nominal_core_weak_installed_and_kernel_of_rows
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j L
    g group v K low core (hk.trans hlow) sub u ξ within hp hx a t ae pt smooth hf hd hsf hds solved
    labels frame metric positive coords
  exact ⟨ans.2.2,ans.2.1⟩

theorem FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords shape der w.2 sign := by
  intro c A D₁ w hw x
  exact FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_at_frame
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order r κ jets total geometry hr hk
    chart cores inside menu i smooth hf hd hsf hds solved labels metric positive coords w hw (frame x)

theorem FiniteGaussianChartRooms.nominal_success_on_unit_core
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (sign : ℝ) (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menu : FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
      ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) (gonto : ∀ k : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4),Surjective (Hold k))
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : ∀ x,CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    ∀ w∈nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i),
      let x := (extChartAt IM c).symm w.1.1
      let fr := completeObservationMap labels (Nrm x) (frame x)
      let shape := fr.comp (A w.1)
      let der := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
      shape w.2=0 ∧ InstalledCubicSuccess j metric coords shape der w.2 sign := by
  have strong := FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order r κ jets total geometry hr hk
    chart cores inside menu i gonto smooth hf hd hsf hds solved labels frame metric positive coords
  intro c A D₁ w hw
  exact ⟨(strong w hw).1,(strong w hw).2.forget⟩

/-- Total kernel section for an early field. On the entire compact
source it is the second Euclidean coordinate, hence continuous even
if the shape changes rank away from that source. -/
def nominalKernelSection {A : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (shape : A×Fibre→Fibre→L[ℝ] V) (w : A×Fibre) : (shape w).ker :=
  if h : shape w w.2=0 then ⟨w.2,h⟩ else 0

theorem nominalKernelSection_on {A : Type*} [TopologicalSpace A] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (shape : A×Fibre→Fibre→L[ℝ] V)
    (B : Set (A×Fibre)) (inside : ∀ w∈B,shape w w.2=0) :
    EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B ∧
      ContinuousOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) B := by
  have eq : EqOn (fun w => ((nominalKernelSection shape w : (shape w).ker) : Fibre)) Prod.snd B := by
    intro w hw
    simp only [nominalKernelSection,dif_pos (inside w hw)]
  exact ⟨eq,continuous_snd.continuousOn.congr eq⟩

/-- Full early fields for P04's orthogonal-output sampling. Both signs
use one compact set of real chart coordinates and one nominal pair of
operators. For either sign the corresponding earlier Gaussian numerical
room supplies its own group at each original physical unit stress. -/
theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_cover
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  intro c B A D₁
  have shell := FiniteGaussianChartRooms.compact_unit_marks_of_cover
    j chart cores inside (menus 1 (Or.inl rfl)) hr
  have compact : IsCompact B := nominalUnitChartCore_compact_of_fixed_shell (f:=f)
    b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j
    g shell smooth (cores i) (compactCores i) (inside i)
  have hit : ∀ w∈B,w.1.1∈(extChartAt IM c).target :=
    nominalUnitChartCore_in_target (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
      weight Radii baseField parameter bounded c j g (inside i)
  have into : MapsTo (Prod.fst : Host₀×Fibre→Host₀) B
      ((extChartAt IM c).target ×ˢ (univ : Set (Vel×ℝ))) := fun w hw => ⟨hit w hw,mem_univ _⟩
  have dif := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter
    bounded c j smooth hf hd hsf hds solved
  refine ⟨compact,hit,dif.1.continuousOn.comp continuous_fst.continuousOn into,
    dif.2.continuousOn.comp continuous_fst.continuousOn into,?_⟩
  intro sign hs w hw x frame
  exact FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_at_frame
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old sign order
    r κ jets total geometry hr hk chart cores inside (menus sign hs) i smooth hf hd hsf hds solved
    labels metric positive coords w hw frame

theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_rotation
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  exact FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_cover
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old order r κ jets total geometry hr hk
    chart cores compactCores inside menus i smooth hf hd hsf hds solved labels metric positive coords

theorem FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledWeakCubicSuccess labels j metric coords C₁ D₂ w.2 sign := by
  exact FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_rotation
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i smooth hf hd hsf hds solved labels metric positive coords

theorem FiniteGaussianChartRooms.nominal_unit_sampling_fields
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (old : Par)
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (order : ℕ) (r κ jets total geometry : ℝ) (hr : 0≤r) (hk : 0≤κ)
    {J : Type*} [Fintype J] (chart : J→M) (cores : J→Set M)
    (compactCores : ∀ i,IsCompact (cores i))
    (inside : ∀ i,cores i⊆(extChartAt IM (chart i)).source)
    (menus : ∀ sign : ℝ, sign=1 ∨ sign= -1 →
      FiniteGaussianChartRooms b «D» raw z m ρ sf θ d ds ε δ C code g j chart cores inside
        ord₄ materialRad baseField imm old parameter sign order r κ jets total geometry)
    (i : J) {rad : ℝ} (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)
    (smooth : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight l)) (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (hd : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d l)) (hsf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf l))
    (hds : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds l)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre) (positive : ∀ Q : Fibre,Q≠0→0<metric Q Q)
    (coords : Basis (Fin n) ℝ Model) :
    let c := chart i
    let B := nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField parameter bounded c j g (cores i)
    let A := nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    let D₁ := nominalPacketDerivative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
    IsCompact B ∧ (∀ w∈B,w.1.1∈(extChartAt IM c).target) ∧
      ContinuousOn (fun w : Host₀×Fibre => A w.1) B ∧
      ContinuousOn (fun w : Host₀×Fibre => D₁ w.1) B ∧
      ∀ sign : ℝ,sign=1 ∨ sign= -1 → ∀ w∈B,
        let x := (extChartAt IM c).symm w.1.1
        ∀ frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x,
        let fr := completeObservationMap labels (Nrm x) frame
        let C₁ := fr.comp (A w.1)
        let D₂ := (ContinuousLinearMap.compL ℝ Fibre Obs₀ (CriticalEmbedding.E h) fr).comp (D₁ w.1)
        C₁ w.2=0 ∧ InstalledCubicSuccess j metric coords C₁ D₂ w.2 sign := by
  have weak := FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ) (d:=d) (ds:=ds)
    (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (weight:=weight) (Radii:=Radii) (baseField:=baseField)
    (spray:=spray) (parameter:=parameter) (bounded:=bounded) (j:=j) g imm old regular order r κ jets total geometry hr hk
    chart cores compactCores inside menus i geom smooth hf hd hsf hds solved labels metric positive coords
  intro c B A D₁
  refine ⟨weak.1,weak.2.1,weak.2.2.1,weak.2.2.2.1,?_⟩
  intro sign hs w hw x frame
  have win := weak.2.2.2.2 sign hs w hw frame
  exact ⟨win.1,win.2.forget⟩

#print axioms FiniteGaussianChartRooms.nominal_weak_success_on_unit_core_at_frame
#print axioms FiniteGaussianChartRooms.nominal_weak_success_on_unit_core
#print axioms FiniteGaussianChartRooms.nominal_success_on_unit_core
#print axioms nominalKernelSection
#print axioms nominalKernelSection_on
#print axioms FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_cover
#print axioms FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields_of_rotation
#print axioms FiniteGaussianChartRooms.nominal_weak_unit_sampling_fields
#print axioms FiniteGaussianChartRooms.nominal_unit_sampling_fields

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
