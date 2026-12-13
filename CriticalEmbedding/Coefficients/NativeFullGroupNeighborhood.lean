import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.Coefficients.NativeWeakGroupPersistence
import CriticalEmbedding.Coefficients.NativeCubicGroupPersistence

/-! Simultaneous local persistence of the elected signed physical
group data. The two weak readings, all left tensors, and the complete
masked cubic table come from one continuation of the original groups. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

private theorem groupWeakReading_congr {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (onto : Surjective C) (u v : X)
    (a : rightAt W C u) (b : rightAt W C v) (hu : u=v) (ha : a.val=b.val) :
    weakReading W C onto u a=weakReading W C onto v b := by
  subst v
  exact congrArg (weakReading W C onto u) (Subtype.ext ha)

private theorem between_congr {U X Y : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y]
    {L L' : U ≃ₗ[ℝ] X} {R R' : U ≃ₗ[ℝ] Y} (hL : L = L') (hR : R = R') :
    L.symm.trans R = L'.symm.trans R' := by
  cases hL
  cases hR
  rfl

private theorem span_of_center_frames {J Y A B I : Type*} [AddCommGroup Y] [Module ℝ Y]
    (table : (I → A) → (Fin 2 → B) → J → Y) (l l₀ : I → A) (r r₀ : Fin 2 → B)
    (hl : ∀ i, l i = l₀ i) (hr : ∀ i, r i = r₀ i)
    (full : Submodule.span ℝ (range (table l₀ r₀)) = ⊤) :
    Submodule.span ℝ (range (table l r)) = ⊤ := by
  rw [funext hl,funext hr]
  exact full

/- Form the common window without exposing the compressed operator
or the dependent right and left kernels to the existential constructors.
The three sources are nested. Only their smoothness fields need restriction. -/
private theorem fullWindowIntro {I J Z X K W T : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (c : Z) (U V A : Set Z) (subV : V ⊆ U) (subA : A ⊆ V)
    (op : IsOpen A) (atA : c ∈ A)
    (u : I → Z → X) (r : I → Z → Fin 2 → X) (l : I → Z → Fin 96 → K)
    (col : Z → I → J → T) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (read : Z → X → X → W)
    (point : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → (I → J → T) → Prop)
    (initial : ∀ j,u j c = u₀ j ∧ (∀ i,r j c i = r₀ j i) ∧ ∀ i,l j c i = l₀ j i)
    (smooth : ∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U)
    (ws : ∀ i : I × Fin 2,ContDiffOn ℝ ∞ (fun w => read w (u i.1 w) (r i.1 w i.2)) V)
    (cs : ∀ j h,ContDiffOn ℝ ∞ (fun w => col w j h) A)
    (all : ∀ w∈A,point w (fun j => u j w) (fun j => r j w) (fun j => l j w) (col w)) :
    ∃ («D» : Set Z) (v : I → Z → X) (s : I → Z → Fin 2 → X)
      (t : I → Z → Fin 96 → K) (p : Z → I → J → T),
      IsOpen «D» ∧ c∈«D» ∧
      (∀ j,v j c = u₀ j ∧ (∀ i,s j c i = r₀ j i) ∧ ∀ i,t j c i = l₀ j i) ∧
      (∀ j,ContDiffOn ℝ ∞ (v j) «D» ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => s j w i) «D») ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => t j w i) «D») ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => read w (v j w) (s j w i)) «D») ∧
        ∀ h,ContDiffOn ℝ ∞ (fun w => p w j h) «D») ∧
      ∀ w∈«D»,point w (fun j => v j w) (fun j => s j w) (fun j => t j w) (p w) := by
  have sub := subA.trans subV
  exact ⟨A,u,r,l,col,op,atA,initial,fun j =>
    ⟨((smooth j).1).mono sub,fun i => ((smooth j).2.1 i).mono sub,
      fun i => ((smooth j).2.2 i).mono sub,fun i => (ws (j,i)).mono subA,cs j⟩,all⟩

/- The signed, weak and spanning tests are predicates on the same
rows. Keep the three nested open sets and all functions unchanged.
The choice of witnesses and all restrictions of smooth functions are
made here, before specializing to a physical kernel. -/
section FullWindows
variable {I J Z X K W T : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

private def fullWindowData
    (c : Z) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (signed : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → Prop)
    (U : Set Z) (u : I → Z → X) (r : I → Z → Fin 2 → X) (l : I → Z → Fin 96 → K) : Prop :=
  IsOpen U ∧ c ∈ U ∧
    (∀ j,u j c = u₀ j ∧ (∀ i,r j c i = r₀ j i) ∧ ∀ i,l j c i = l₀ j i) ∧
    (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) ∧
    ∀ w∈U,signed w (fun j => u j w) (fun j => r j w) (fun j => l j w)

private def fullWeakPass
    (c : Z) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (signed : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → Prop)
    (read : Z → X → X → W)
    (valid : Z → (I → X) → (I → Fin 2 → X) → Prop) : Prop :=
  ∀ (U : Set Z) (u : I → Z → X) (r : I → Z → Fin 2 → X) (l : I → Z → Fin 96 → K),
    fullWindowData c u₀ r₀ l₀ signed U u r l →
    ∃ V : Set Z,IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧
      (∀ i : I × Fin 2,ContDiffOn ℝ ∞ (fun w => read w (u i.1 w) (r i.1 w i.2)) V) ∧
      ∀ w∈V,valid w (fun j => u j w) (fun j => r j w)

private def fullCubicPass
    (c : Z) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (signed : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → Prop)
    (spanAt : Z → (I → Fin 2 → X) → (I → Fin 96 → K) → (I → J → T) → Prop) : Prop :=
  ∀ (U : Set Z) (u : I → Z → X) (r : I → Z → Fin 2 → X) (l : I → Z → Fin 96 → K),
    fullWindowData c u₀ r₀ l₀ signed U u r l →
    ∃ (A : Set Z) (col : Z → I → J → T),IsOpen A ∧ c ∈ A ∧ A ⊆ U ∧
      (∀ g j,ContDiffOn ℝ ∞ (fun w => col w g j) A) ∧
      ∀ w∈A,spanAt w (fun j => r j w) (fun j => l j w) (col w)

private def fullWindowResult
    (c : Z) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (read : Z → X → X → W)
    (point : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → (I → J → T) → Prop) : Prop :=
    ∃ («D» : Set Z) (v : I → Z → X) (s : I → Z → Fin 2 → X)
      (t : I → Z → Fin 96 → K) (p : Z → I → J → T),
      IsOpen «D» ∧ c∈«D» ∧
      (∀ j,v j c = u₀ j ∧ (∀ i,s j c i = r₀ j i) ∧ ∀ i,t j c i = l₀ j i) ∧
      (∀ j,ContDiffOn ℝ ∞ (v j) «D» ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => s j w i) «D») ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => t j w i) «D») ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => read w (v j w) (s j w i)) «D») ∧
        ∀ h,ContDiffOn ℝ ∞ (fun w => p w j h) «D») ∧
      ∀ w∈«D»,point w (fun j => v j w) (fun j => s j w) (fun j => t j w) (p w)

private theorem fullWindowCombine
    (c : Z) (u₀ : I → X) (r₀ : I → Fin 2 → X) (l₀ : I → Fin 96 → K)
    (signed : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → Prop)
    (read : Z → X → X → W)
    (point : Z → (I → X) → (I → Fin 2 → X) → (I → Fin 96 → K) → (I → J → T) → Prop)
    (valid : Z → (I → X) → (I → Fin 2 → X) → Prop)
    (spanAt : Z → (I → Fin 2 → X) → (I → Fin 96 → K) → (I → J → T) → Prop)
    (start : ∃ U u r l,fullWindowData c u₀ r₀ l₀ signed U u r l)
    (weak : fullWeakPass c u₀ r₀ l₀ signed read valid)
    (cubic : fullCubicPass c u₀ r₀ l₀ signed spanAt)
    (cert : ∀ w u r l col,signed w u r l → valid w u r → spanAt w r l col → point w u r l col) :
    fullWindowResult c u₀ r₀ l₀ read point := by
  obtain ⟨U,u,r,l,data⟩ := start
  obtain ⟨V,op,hc,subV,ws,ind⟩ := weak U u r l data
  have smooth := data.2.2.2.1
  have nextData : fullWindowData c u₀ r₀ l₀ signed V u r l :=
    ⟨op,hc,data.2.2.1,fun j => ⟨((smooth j).1).mono subV,
      fun i => ((smooth j).2.1 i).mono subV,fun i => ((smooth j).2.2 i).mono subV⟩,
      fun w hw => data.2.2.2.2 w (subV hw)⟩
  obtain ⟨A,col,opened,here,subA,cs,full⟩ := cubic V u r l nextData
  exact fullWindowIntro c U V A subV subA opened here u r l col u₀ r₀ l₀ read point
    data.2.2.1 smooth ws cs (fun w hw =>
      cert w _ _ _ _ (nextData.2.2.2.2 w (subA hw)) (ind w (subA hw)) (full w hw))

end FullWindows

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
local notation "Freq" => Frequency (n/20)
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
end
attribute [local instance] oldNorm oldSpace oldFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance fullNeighborhoodFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

/-- All the original tensor identities and the complete cubic rank
tests at a single point in the material coordinate neighborhood. -/
def MaterialKernelPatch.fullGroupAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (tested : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) : Prop :=
  let C' := AtCompression q x hx imm
  let s := MarkAt q x
  let W' := Forms b P s
  let k := sprayMark ord (μ x)
  let hs := P.within_support (materialRawDecode (n := n) q,x) hx
  let cot := P.cotangentReindex s hs
  let e := P.stress_between_marks b q a ha x hx imm
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let native := P.nativeStressAtMark b q x hx imm
  let Q := fun j i => e (encode.symm (l j i))
  LinearIndependent ℝ (fun i : G×Fin 96 => native (Q i.1 i.2)) ∧
    (∀ T v₁ v₂,pencilAt W' C' v₁ v₂ T=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      (native T).val (cot v₁) (cot v₂)) ∧
    (∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (encode.symm tested))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧
      ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=Q j i) ∧
    ∃ (onto : Surjective C') (right : ∀ j i,r j i∈rightAt W' C' (u j)),
      let weak := fun i : G × Fin 2 => P.physicalWeakReading b q s hs imm onto (u i.1) ⟨r i.1 i.2,right i.1 i.2⟩
      LinearIndependent ℝ weak ∧
        (∀ i j,weak i (MC radius B (materialRawDecode (n := n) q) k (P.heldCoord x hs (finBasis ℝ P.domain j)))=
          P.weakBasisValues b q x (u i.1) (r i.1 i.2) j) ∧
        (∀ i (t : (Hold k).ker),weak i (MC radius B (materialRawDecode (n := n) q) k t)=
          packetPolarRow (n := n) (M := M) k.1 (cot (u i.1)) (cot (r i.1 i.2)) t.val) ∧
        ∀ j,Submodule.span ℝ (range (col j))=⊤ ∧
          col j=P.signedMaterialCubic b q a ha x hx imm (l j) (r j) ∧
          ∀ h ν d₀ d₁,
            let cov := terminalCovector (I := IM) «D» raw z k.1 (sprayLabel n h)
            let Y := fun i => P.heldTensor b s hs (Q j i).val
            col j h ν d₀ d₁=installedOptionalMask «D» sf ds (sprayLabel n h) k.1 *
              originalSquare (I := IM) k.1 cov (Y d₁) * cov (originalStressTangent k.1 (Y d₀) (cot (r j ν)))

def MaterialKernelPatch.fullGroupNeighborhood
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) : Prop :=
  let C₀ := AtCompression q a ha imm
  let encode := cubicKernelCoordinatesEquiv C₀.ker
  let Z := ChartSpace × CubicKernelCoordinates C₀.ker
  let c := (a,encode τ)
  ∃ (V : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov)
    (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker) (col : Z → G → Label → Table),
    IsOpen V ∧ c∈V ∧
      (∀ j,u j c=(F.mark j).u ∧ (∀ i,r j c i=((F.mark j).rightPair i).val) ∧
        ∀ i,l j c i=encode ((F.mark j).leftVector i)) ∧
      (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
        (∀ i,ContDiffOn ℝ ∞ (fun w => P.weakBasisValues b q w.1 (u j w) (r j w i)) V) ∧
        ∀ h,ContDiffOn ℝ ∞ (fun w => col w j h) V) ∧
      ∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
        P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane pivot (fun j => u j w) (fun j => r j w)
          (fun j => l j w) (col w)

-- The signed input uses the identity gauge. Compare the forward
-- maps once, before either inverse is applied to a chosen basis.
set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.fullGraphFrame
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    P.graphFrameEquiv b q x hx imm =
      P.augmentedKernelEquiv b (P.signedMarkInput q x) (P.signedMarkInput_in q x hx) imm := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  rfl

-- Identify the entire transition map before applying it to any column.
set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.fullTransition
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    P.frameBetweenMarks b q a ha x hx imm = P.stress_between_marks b q a ha x hx imm :=
  between_congr (P.fullGraphFrame b q a ha imm) (P.fullGraphFrame b q x hx imm)

set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.fullColumnFrame
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (r : Fin 2 → Cov) :
    let s := MarkAt q x
    let C' := AtCompression q x hx imm
    let e := P.stress_between_marks b q a ha x hx imm
    let dec := (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm
    P.signedMaterialCubic b q a ha x hx imm l r =
      fun h => P.cubicMask s h • markedCubicColumn
        (fun i => kernelForm (Forms b P s) C' (e (dec (l i)))) r (P.cubicBeta s h) := by
  intro s C' e dec
  let readColumn (t : (AtCompression q a ha imm).ker ≃ₗ[ℝ] C'.ker) (h : Label) : Table :=
    P.cubicMask s h • markedCubicColumn
      (fun i => kernelForm (Forms b P s) C' (t (dec (l i)))) r (P.cubicBeta s h)
  exact congrArg readColumn (P.fullTransition b q a ha x hx imm)

-- Keep the graph inverse out of the center computation. Read the column
-- in the signed frame and cancel that frame at its own center.
private theorem fullSpanRead {J Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {c d : J → Y} (eq : c = d) (full : Submodule.span ℝ (range d) = ⊤) :
    Submodule.span ℝ (range c) = ⊤ := eq.symm ▸ full

private theorem fullDecodedAtCenter {X Y : Type*} (enc : X ≃ Y)
    (e : X → X) (id₀ : ∀ x, e x = x) {y : Y} {x : X} (h : y = enc x) :
    e (enc.symm y) = x :=
  (id₀ _).trans ((congrArg enc.symm h).trans (enc.symm_apply_apply x))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullCenterSpan
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    let C₀ := AtCompression q a ha imm
    let s := MarkAt q a
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let table := fun (v : Fin 96 → C₀.ker) (d : Fin 2 → Cov) (h : Label) =>
      P.cubicMask s h • markedCubicColumn (fun i => kernelForm (Forms b P s) C₀ (v i)) d (P.cubicBeta s h)
    ∀ (l : Fin 96 → CubicKernelCoordinates C₀.ker) (r : Fin 2 → Cov)
      (v : Fin 96 → C₀.ker) (d : Fin 2 → Cov),
      (∀ i, l i = enc (v i)) → (∀ i, r i = d i) →
      Submodule.span ℝ (range (table v d)) = ⊤ →
      Submodule.span ℝ (range (P.signedMaterialCubic b q a ha a ha imm l r)) = ⊤ := by
  intro C₀ s enc table l r v d hl hr full
  let e := P.stress_between_marks b q a ha a ha imm
  exact fullSpanRead (P.fullColumnFrame b q a ha a ha imm l r)
    (span_of_center_frames table (fun i => e (enc.symm (l i))) v r d
      (fun i => fullDecodedAtCenter enc.toEquiv e (P.stress_between_marks_refl b q a ha imm) (hl i))
      hr full)

-- Compare whole weak families on the abstract compression.
private theorem fullWeakCenter {X E I : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (onto : Surjective C) (u v : I → X)
    (a : ∀ j, Fin 2 → rightAt W C (u j)) (d : ∀ j, Fin 2 → rightAt W C (v j))
    (hu : ∀ j, u j = v j) (hr : ∀ j i, (a j i).val = (d j i).val)
    (ind : LinearIndependent ℝ (fun i : I × Fin 2 => weakReading W C onto (v i.1) (d i.1 i.2))) :
    LinearIndependent ℝ (fun i : I × Fin 2 => weakReading W C onto (u i.1) (a i.1 i.2)) := by
  have eq : (fun i : I × Fin 2 => weakReading W C onto (u i.1) (a i.1 i.2)) =
      (fun i : I × Fin 2 => weakReading W C onto (v i.1) (d i.1 i.2)) :=
    funext fun i => groupWeakReading_congr W C onto _ _ _ _ (hu i.1) (hr i.1 i.2)
  exact eq.symm ▸ ind

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullEntryRead
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (l : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (r : Fin 2 → Cov)
    (col : Label → Table) (eq : col = P.signedMaterialCubic b q a ha x hx imm l r) :
    let s := MarkAt q x
    let k := sprayMark ord (μ x)
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let e := P.stress_between_marks b q a ha x hx imm
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    ∀ h ν d₀ d₁,
      let cov := terminalCovector (I := IM) «D» raw z k.1 (sprayLabel n h)
      let Y := fun i => P.heldTensor b s hs (e (enc.symm (l i))).val
      col h ν d₀ d₁=installedOptionalMask «D» sf ds (sprayLabel n h) k.1 *
        originalSquare (I := IM) k.1 cov (Y d₁) *
          cov (originalStressTangent k.1 (Y d₀) (P.cotangentReindex s hs (r ν))) := by
  intro s k hs e enc h ν i j
  have row := eq.trans (P.fullColumnFrame b q a ha x hx imm l r)
  exact (congrArg (fun t : Label → Table => t h ν i j) row).trans
    (P.actual_cubic_column b hf q s hs imm (fun d => e (enc.symm (l d))) r h ν i j)

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullPointPack
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (tested : CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) :
  let C' := AtCompression q x hx imm
  let s := MarkAt q x
  let W' := Forms b P s
  let k := sprayMark ord (μ x)
  let hs := P.within_support (materialRawDecode (n := n) q,x) hx
  let cot := P.cotangentReindex s hs
  let e := P.stress_between_marks b q a ha x hx imm
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let native := P.nativeStressAtMark b q x hx imm
  let Q := fun j i => e (encode.symm (l j i))
  (LinearIndependent ℝ (fun i : G×Fin 96 => native (Q i.1 i.2)) ∧
    (∀ T v₁ v₂,pencilAt W' C' v₁ v₂ T=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
      (native T).val (cot v₁) (cot v₂)) ∧
    (∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (encode.symm tested))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
      ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=Q j i)) →
  ∀ (onto : Surjective C') (right : ∀ j i,r j i∈rightAt W' C' (u j)),
      let weak := fun i : G × Fin 2 =>
        (weakReading W' C' onto (u i.1) ⟨r i.1 i.2,right i.1 i.2⟩).comp (P.normalCoord s imm).toLinearMap
      LinearIndependent ℝ weak →
        (∀ i j,weak i (MC radius B (materialRawDecode (n := n) q) k (P.heldCoord x hs (finBasis ℝ P.domain j)))=
          P.weakBasisValues b q x (u i.1) (r i.1 i.2) j) →
      (∀ j, col j = P.signedMaterialCubic b q a ha x hx imm (l j) (r j) ∧
        Submodule.span ℝ (range (col j)) = ⊤) →
      P.fullGroupAt b q a ha x hx imm tested sign plane pivot u r l col := by
  intro C' s W' k hs cot e encode native Q source onto right weak ind values same
  exact ⟨source.1,source.2.1,fun j =>
    let h := source.2.2 j
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩,
    onto,right,ind,values,
    fun i t => P.physicalWeakReading_apply b q s hs imm onto (u i.1) ⟨r i.1 i.2,right i.1 i.2⟩ t,
    fun j => ⟨(same j).2,(same j).1,
      P.fullEntryRead b q a ha x hx imm hf (l j) (r j) (col j) (same j).1⟩⟩

private theorem fullProofWitness {A : Prop} {B : A → Prop} (h : ∃ a, B a) : A ∧ ∀ a, B a :=
  Exists.elim h fun a b => ⟨a, fun _ => b⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private def MaterialKernelPatch.fullSignedAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (w : ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) : Prop :=
  let x := w.1
  let tested := w.2
  ∃ hx : (q,x)∈P.rawSource,
    let C' := AtCompression q x hx imm
    let s := MarkAt q x
    let W' := Forms b P s
    let k := sprayMark ord (μ x)
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    let cot := P.cotangentReindex s hs
    let e := P.stress_between_marks b q a ha x hx imm
    let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let native := P.nativeStressAtMark b q x hx imm
    let Q := fun j i => e (encode.symm (l j i))
    (LinearIndependent ℝ (fun i : G×Fin 96 => native (Q i.1 i.2)) ∧
      (∀ T v₁ v₂,pencilAt W' C' v₁ v₂ T=HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M k.1)
        (native T).val (cot v₁) (cot v₂)) ∧
      (∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
        0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (encode.symm tested))).val ∧
        finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
        ∃ basis : Module.Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=Q j i))

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private def MaterialKernelPatch.fullWeakAt
    (q : Parameter) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (u : G → Cov) (r : G → Fin 2 → Cov) : Prop :=
  ∃ hx : (q,x)∈P.rawSource,
    let C' := AtCompression q x hx imm
    let s := MarkAt q x
    let W' := Forms b P s
    let k := sprayMark ord (μ x)
    let hs := P.within_support (materialRawDecode (n := n) q,x) hx
    ∃ (right : ∀ j i,r j i∈rightAt W' C' (u j)) (onto : Surjective C'),
      let weak := fun i : G × Fin 2 =>
        (weakReading W' C' onto (u i.1) ⟨r i.1 i.2,right i.1 i.2⟩).comp (P.normalCoord s imm).toLinearMap
      LinearIndependent ℝ weak ∧
        ∀ i j,weak i (MC radius B (materialRawDecode (n := n) q) k (P.heldCoord x hs (finBasis ℝ P.domain j)))=
          P.weakBasisValues b q x (u i.1) (r i.1 i.2) j

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private def MaterialKernelPatch.fullCubicAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) : Prop :=
  ∃ hx : (q,w.1)∈P.rawSource, ∀ j,
    col j = P.signedMaterialCubic b q a ha w.1 hx imm (l j) (r j) ∧
      Submodule.span ℝ (range (col j)) = ⊤

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private def MaterialKernelPatch.fullPacketAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (w : ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table) : Prop :=
  ∃ hx : (q,w.1)∈P.rawSource,
    P.fullGroupAt b q a ha w.1 hx imm w.2 sign plane pivot u r l col

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullPointCert
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (w : ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (col : G → Label → Table)
    (signed : P.fullSignedAt b q a ha imm sign plane pivot w u r l)
    (valid : P.fullWeakAt b q imm w.1 u r)
    (full : P.fullCubicAt b q a ha imm w r l col) :
    P.fullPacketAt b q a ha imm sign plane pivot w u r l col := by
  refine Exists.elim signed ?_
  intro hx source
  refine Exists.elim valid ?_
  intro hw rights
  refine Exists.elim rights ?_
  intro right regular
  refine Exists.elim regular ?_
  intro onto vals
  refine Exists.elim full ?_
  intro hc same
  exact ⟨hx,P.fullPointPack b q a ha w.1 hx imm w.2 sign plane pivot u r l col hf
    source onto right vals.1 vals.2 same⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullSignedRight
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (w : ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (signed : P.fullSignedAt b q a ha imm sign plane pivot w u r l) :
    ∃ hx : (q,w.1)∈P.rawSource,∀ j i,
      r j i∈rightAt (Forms b P (MarkAt q w.1)) (AtCompression q w.1 hx imm) (u j) := by
  refine Exists.elim signed ?_
  intro hx h
  exact ⟨hx,fun j => (h.2.2 j).2.2.2.2.1⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullSignedStart
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    P.electedFamilyNeighborhood b q a ha imm F →
    ∃ U u r l,fullWindowData (a,encode τ)
      (fun j => (F.mark j).u) (fun j i => ((F.mark j).rightPair i).val)
      (fun j i => encode ((F.mark j).leftVector i))
      (P.fullSignedAt b q a ha imm sign plane pivot)
      U u r l := by
  intro C₀ encode signed
  exact signed

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullWeakStep
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    fullWeakPass (a,encode τ)
      (fun j => (F.mark j).u) (fun j i => ((F.mark j).rightPair i).val)
      (fun j i => encode ((F.mark j).leftVector i))
      (P.fullSignedAt b q a ha imm sign plane pivot)
      (fun w => P.weakBasisValues b q w.1) (fun w => P.fullWeakAt b q imm w.1) := by
  intro C₀ encode U u r l data
  let E := ChartSpace × CubicKernelCoordinates C₀.ker
  let c : E := (a,encode τ)
  have op := data.1
  have zU := data.2.1
  have init := data.2.2.1
  have smooth := data.2.2.2.1
  have selected (w : E) (hw : w∈U) := fullProofWitness (P.fullSignedRight b q a ha imm sign plane pivot w
    (fun j => u j w) (fun j => r j w) (fun j => l j w) (data.2.2.2.2 w hw))
  have admitted (w : E) (hw : w∈U) : (q,w.1)∈P.rawSource := (selected w hw).1
  have rr (w : E) (hw : w∈U) (j : G) (i : Fin 2) :
      r j w i∈rightAt (Forms b P (MarkAt q w.1)) (AtCompression q w.1 (admitted w hw) imm) (u j w) :=
    (selected w hw).2 (admitted w hw) j i
  let W₀ := Forms b P (MarkAt q a)
  have weakAt := fullWeakCenter (I:=G) (X:=Cov) (E:=Fin (n-1) → ℝ) W₀ C₀ onto
    (fun j => u j c) (fun j => (F.mark j).u) (fun j i => ⟨r j c i,rr c zU j i⟩)
    (fun j => (F.mark j).rightPair) (fun j => (init j).1) (fun j => (init j).2.1) F.weak_independent
  refine Exists.elim (P.weak_group_window (Z:=E) b q c U op zU Prod.fst admitted contDiffOn_fst
    imm hf hflag hsite u r (fun j => (smooth j).1) (fun j => (smooth j).2.1) rr onto weakAt) ?_
  intro V weak
  refine ⟨V,weak.1,weak.2.1,weak.2.2.1,weak.2.2.2.1,?_⟩
  intro w hw
  refine Exists.elim (weak.2.2.2.2 w hw) ?_
  intro hU regular
  exact ⟨admitted w hU,rr w hU,regular⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullCubicStep
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    fullCubicPass (a,encode τ)
      (fun j => (F.mark j).u) (fun j i => ((F.mark j).rightPair i).val)
      (fun j i => encode ((F.mark j).leftVector i))
      (P.fullSignedAt b q a ha imm sign plane pivot)
      (P.fullCubicAt b q a ha imm) := by
  intro C₀ encode U u r l data
  let E := ChartSpace × CubicKernelCoordinates C₀.ker
  let c : E := (a,encode τ)
  have op := data.1
  have zU := data.2.1
  have init := data.2.2.1
  have smooth := data.2.2.2.1
  have selected (w : E) (hw : w∈U) := fullProofWitness (P.fullSignedRight b q a ha imm sign plane pivot w
    (fun j => u j w) (fun j => r j w) (fun j => l j w) (data.2.2.2.2 w hw))
  have admitted (w : E) (hw : w∈U) : (q,w.1)∈P.rawSource := (selected w hw).1
  have full (j : G) := P.fullCenterSpan b q a ha imm (l j c) (r j c)
    (F.mark j).leftVector (fun i => ((F.mark j).rightPair i).val)
    (init j).2.2 (init j).2.1 (F.mark j).cubic
  refine Exists.elim (P.cubic_group_window (Z:=E) b q c U op zU Prod.fst admitted contDiffOn_fst
    imm hf hflag hsite l r (fun j => (smooth j).2.2) (fun j => (smooth j).2.1) full) ?_
  intro A hA
  refine Exists.elim hA ?_
  intro col cubic
  refine ⟨A,col,cubic.1,cubic.2.1,cubic.2.2.1,cubic.2.2.2.1,?_⟩
  intro w hw
  refine Exists.elim (cubic.2.2.2.2 w hw) ?_
  intro hU same
  exact ⟨admitted w hU,same⟩

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullNeighborhoodOfSigned
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (signed : P.electedFamilyNeighborhood b q a ha imm F) :
    P.fullGroupNeighborhood b q a ha imm F := by
  let C₀ := AtCompression q a ha imm
  let encode := cubicKernelCoordinatesEquiv C₀.ker
  exact fullWindowCombine (I:=G) (J:=Label) (Z:=ChartSpace × CubicKernelCoordinates C₀.ker)
    (X:=Cov) (K:=CubicKernelCoordinates C₀.ker) (W:=Fin (finrank ℝ P.domain) → ℝ) (T:=Table)
    (a,encode τ)
      (fun j => (F.mark j).u) (fun j i => ((F.mark j).rightPair i).val)
      (fun j i => encode ((F.mark j).leftVector i))
      (P.fullSignedAt b q a ha imm sign plane pivot)
      (fun w => P.weakBasisValues b q w.1)
      (P.fullPacketAt b q a ha imm sign plane pivot)
      (fun w => P.fullWeakAt b q imm w.1)
      (P.fullCubicAt b q a ha imm)
      (P.fullSignedStart b q a ha imm F signed)
      (P.fullWeakStep b q a ha imm F hf hflag hsite)
      (P.fullCubicStep b q a ha imm F hf hflag hsite)
      (P.fullPointCert b q a ha imm sign plane pivot hf)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The elected left bases and directions persist on a common open
set in the real mark and stress. All physical weak readings remain
independent and every original masked cubic group spans its target. -/
theorem MaterialKernelPatch.full_group_neighborhood
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      P.fullGroupNeighborhood b q a ha imm F := by
  intro C₀ encode W₀ onto τ sign plane pivot F
  exact P.fullNeighborhoodOfSigned b q a ha imm F hf hflag hsite
    (P.signed_material_neighborhood b room q a ha imm hf hflag hsite onto τ sign plane pivot F)

/-- At the named original fiber, each nonzero material stress and
either sign are tested before choosing the plane and all its groups. -/
def MaterialKernelPatch.physicalGroupNeighborhoodAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let native := P.nativeStressAtMark b q a ha imm
  ∀ σ : NativeKer radius B (materialRawDecode (n := n) q) (sprayMark ord (μ a)),σ≠0 →
    ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (onto : Surjective C₀) (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ family : RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label) (Forms b P s) C₀ onto (native.symm σ) sign plane
          (Reg s) (originalMaterialPivot (X := Cov) j) (P.cubicBeta s) (P.cubicMask s) n,
          P.fullGroupNeighborhood b q a ha imm family

/- Use the actual signed witnesses from the existing rotation and fiber
theorems, including the prescribed inverse image of the stress. -/
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.fullPhysicalOfSigned
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (signed : P.signedNeighborhoodAt b q a ha imm) :
    P.physicalGroupNeighborhoodAt b q a ha imm := by
  unfold MaterialKernelPatch.physicalGroupNeighborhoodAt
  intro s C₀ native σ hσ sign hs
  refine Exists.elim (signed σ hσ sign hs) ?_
  intro onto planes
  refine Exists.elim planes ?_
  intro plane pivots
  refine Exists.elim pivots ?_
  intro j row
  refine Exists.elim row.2 ?_
  intro F initial
  exact ⟨onto,plane,j,row.1,F,P.fullNeighborhoodOfSigned b q a ha imm F hf hflag hsite initial⟩

theorem MaterialKernelPatch.physicalGroupNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.neighborhoodGroupFiber b imm q (MarkAt q a) ha) :
    P.physicalGroupNeighborhoodAt b q a ha imm := by
  exact P.fullPhysicalOfSigned b q a ha imm hf hflag hsite
    (P.signedNeighborhoodAt_of_fiber b room q a ha imm hf hflag hsite fiber)

end MaterialPatchProofs

/-- At every original material mark one of the elected charts carries
the complete weak and cubic neighborhoods for all nonzero physical stresses. The base
point, radius, rotation, and velocity are those of the elected fiber. -/
theorem OriginalRegularSignedGroupRotation.full_physical_groups_at
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : NeighborhoodGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (k : PaidMark n M lo hi) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=k ∧ P.physicalGroupNeighborhoodAt b q a ha imm := by
  refine Exists.elim (OriginalRegularSignedGroupRotation.material_neighborhood_at
    b «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B imm q room hf hflag hsite elected k) ?_
  intro μ patches
  refine Exists.elim patches ?_
  intro P points
  refine Exists.elim points ?_
  intro a sources
  refine Exists.elim sources ?_
  intro ha hit
  exact ⟨μ,P,a,ha,hit.1,P.fullPhysicalOfSigned b q a ha imm hf hflag hsite hit.2⟩

#print axioms MaterialKernelPatch.fullGroupAt
#print axioms MaterialKernelPatch.fullGroupNeighborhood
#print axioms MaterialKernelPatch.full_group_neighborhood
#print axioms MaterialKernelPatch.physicalGroupNeighborhoodAt
#print axioms MaterialKernelPatch.physicalGroupNeighborhoodAt_of_fiber
#print axioms OriginalRegularSignedGroupRotation.full_physical_groups_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
