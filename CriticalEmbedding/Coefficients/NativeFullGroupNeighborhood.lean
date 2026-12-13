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

private theorem liftFullGroupFiber {K V A J : Type*} [AddCommMonoid K] [Module ℝ K]
    [AddCommMonoid V] [Module ℝ V] {onto : Prop}
    (T : K ≃ₗ[ℝ] V) (size : A → Prop)
    (Family : onto → K → ℝ → A → J → Type*)
    (test : ∀ h k sign plane j, Family h k sign plane j → Prop)
    (fiber : ∃ h,∀ k : K,k≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ plane j,size plane ∧ Nonempty (Family h k sign plane j))
    (supply : ∀ h k sign plane j F,test h k sign plane j F) :
    ∀ v : V,v≠0 → ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ h plane j,size plane ∧ ∃ F,test h (T.symm v) sign plane j F := by
  intro v hv sign hs
  have nz : T.symm v ≠ 0 := fun h => hv (T.symm.injective (h.trans (map_zero T.symm).symm))
  obtain ⟨h,all⟩ := fiber
  obtain ⟨plane,j,dim,⟨F⟩⟩ := all (T.symm v) nz sign hs
  exact ⟨h,plane,j,dim,F,supply h _ sign plane j F⟩

private theorem groupWeakReading_congr {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E] (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
    (C : W →ₗ[ℝ] E) (onto : Surjective C) (u v : X)
    (a : rightAt W C u) (b : rightAt W C v) (hu : u=v) (ha : a.val=b.val) :
    weakReading W C onto u a=weakReading W C onto v b := by
  subst v
  exact congrArg (weakReading W C onto u) (Subtype.ext ha)

private theorem span_of_center_frames {J Y A B I : Type*} [AddCommGroup Y] [Module ℝ Y]
    (table : (I → A) → (Fin 2 → B) → J → Y) (l l₀ : I → A) (r r₀ : Fin 2 → B)
    (hl : ∀ i, l i = l₀ i) (hr : ∀ i, r i = r₀ i)
    (full : Submodule.span ℝ (range (table l₀ r₀)) = ⊤) :
    Submodule.span ℝ (range (table l r)) = ⊤ := by
  rw [funext hl,funext hr]
  exact full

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
  let comparison (L : (ModelKer P) ≃ₗ[ℝ] (AtCompression q a ha imm).ker)
      (R : (ModelKer P) ≃ₗ[ℝ] C'.ker) (h : Label) : Table :=
    P.cubicMask s h • markedCubicColumn
      (fun i => kernelForm (Forms b P s) C' (R (L.symm (dec (l i))))) r (P.cubicBeta s h)
  exact congrArg₂ comparison (P.fullGraphFrame b q a ha imm) (P.fullGraphFrame b q x hx imm)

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
  let E := ChartSpace × CubicKernelCoordinates C₀.ker
  let c : E := (a,encode τ)
  obtain ⟨U,u,r,l,op,zU,init,smooth,«on»⟩ :=
    P.signed_material_neighborhood b room q a ha imm hf hflag hsite onto τ sign plane pivot F
  let admitted (w : E) (hw : w∈U) := («on» w hw).choose
  have rr (w : E) (hw : w∈U) (j : G) (i : Fin 2) :
      r j w i∈rightAt (Forms b P (MarkAt q w.1)) (AtCompression q w.1 (admitted w hw) imm) (u j w) :=
    (((«on» w hw).choose_spec.2.2 j).2.2.2.2.1 i)
  have leftCenter (j : G) (i : Fin 96) :
      P.frameBetweenMarks b q a ha a ha imm (encode.symm (l j c i))=(F.mark j).leftVector i := by
    let Q := (F.mark j).leftVector i
    let T := P.graphFrameEquiv b q a ha imm
    exact (congrArg (P.frameBetweenMarks b q a ha a ha imm)
      ((congrArg encode.symm ((init j).2.2 i)).trans (encode.symm_apply_apply Q))).trans
      (T.apply_symm_apply Q)
  have weakAt (i : G × Fin 2) :
      weakReading W₀ C₀ onto (u i.1 c) ⟨r i.1 c i.2,rr c zU i.1 i.2⟩=(F.mark i.1).reading onto i.2 :=
    groupWeakReading_congr W₀ C₀ onto (u i.1 c) (F.mark i.1).u
      ⟨r i.1 c i.2,rr c zU i.1 i.2⟩ ((F.mark i.1).rightPair i.2)
      (init i.1).1 ((init i.1).2.1 i.2)
  have weak := P.weak_group_window b q c U op zU Prod.fst admitted contDiffOn_fst imm hf hflag hsite u r
    (fun j => (smooth j).1) (fun j => (smooth j).2.1) rr onto
    ((congrArg (fun v => LinearIndependent ℝ v) (funext weakAt)).mpr F.weak_independent)
  obtain ⟨V,oV,zV,subV,sweak,validWeak⟩ := weak
  let src (w : E) (hw : w∈V) := admitted w (subV hw)
  have full (j : G) : Submodule.span ℝ (range (P.signedMaterialCubic b q a (src c zV) a (src c zV) imm (l j c) (r j c)))=⊤ := by
    let s := MarkAt q a
    let table (v : Fin 96 → C₀.ker) (d : Fin 2 → Cov) (h : Label) : Table :=
      P.cubicMask s h • markedCubicColumn (fun i => kernelForm W₀ C₀ (v i)) d (P.cubicBeta s h)
    exact span_of_center_frames table
      (fun i => P.frameBetweenMarks b q a ha a ha imm (encode.symm (l j c i)))
      (F.mark j).leftVector (r j c) (fun i => ((F.mark j).rightPair i).val)
      (leftCenter j) (init j).2.1 (F.mark j).cubic
  obtain ⟨A,col,oA,zA,subA,scol,validCubic⟩ := P.cubic_group_window b q c V oV zV Prod.fst src contDiffOn_fst
    imm hf hflag hsite l r (fun j i => ((smooth j).2.2 i).mono subV)
    (fun j i => ((smooth j).2.1 i).mono subV) full
  have sub := subA.trans subV
  refine ⟨A,u,r,l,col,oA,zA,init,fun j => ⟨((smooth j).1).mono sub,fun i => ((smooth j).2.1 i).mono sub,
    fun i => ((smooth j).2.2 i).mono sub,fun i => (sweak (j,i)).mono subA,scol j⟩,?_⟩
  intro w hw
  let hx := admitted w (sub hw)
  refine ⟨hx,?_⟩
  obtain ⟨ind,polar,groups⟩ := («on» w (sub hw)).choose_spec
  obtain ⟨hwU,onto',indWeak,basisValues⟩ := validWeak w (subA hw)
  obtain ⟨hwV,same⟩ := validCubic w hw
  refine ⟨ind,polar,?_,onto',rr w (sub hw),indWeak,basisValues,?_,?_⟩
  · intro j
    obtain ⟨plane',norm,pos,rank,_,basis⟩ := groups j
    exact ⟨plane',norm,pos,rank,basis⟩
  · intro i t
    exact P.physicalWeakReading_apply b q (MarkAt q w.1) (P.within_support (materialRawDecode (n := n) q,w.1) hx)
      imm onto' (u i.1 w) ⟨r i.1 w i.2,rr w (sub hw) i.1 i.2⟩ t
  · intro j
    refine ⟨(same j).2,(same j).1,?_⟩
    have row := (same j).1.trans (P.fullColumnFrame b q a ha w.1 hx imm (l j w) (r j w))
    intro h ν i k
    exact (congrArg (fun t : Label → Table => t h ν i k) row).trans
      (P.actual_cubic_column b hf q (MarkAt q w.1)
        (P.within_support (materialRawDecode (n := n) q,w.1) hx) imm
        (fun d₀ => P.stress_between_marks b q a ha w.1 hx imm (encode.symm (l j w d₀)))
        (r j w) h ν i k)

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

theorem MaterialKernelPatch.physicalGroupNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.neighborhoodGroupFiber b imm q (MarkAt q a) ha) :
    P.physicalGroupNeighborhoodAt b q a ha imm := by
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let jPivot := fun j : Fin (finrank ℝ Cov) => originalMaterialPivot (X := Cov) j
  let family := fun (onto : Surjective C₀) (τ : ↥C₀.ker) (sign : ℝ)
    (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)) =>
    RegularSignedGroupFamily (X := Cov) (E := Fin (n-1) → ℝ) (J := Label)
      (Forms b P s) C₀ onto τ sign plane (Reg s) (jPivot j) (P.cubicBeta s) (P.cubicMask s) n
  let test := fun h k sign plane j (F : family h k sign plane j) =>
    P.fullGroupNeighborhood b q a ha imm (onto := h) (τ := k) (sign := sign)
      (plane := plane) (pivot := jPivot j) F
  have supply := P.full_group_neighborhood b room q a ha imm hf hflag hsite
  have result := liftFullGroupFiber (onto := Surjective C₀)
    (P.nativeStressAtMark b q a ha imm) (fun plane : Submodule ℝ Cov => finrank ℝ plane = n/9)
    family test fiber (fun h k sign plane j F => supply h k sign plane (jPivot j) F)
  exact result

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
  obtain ⟨centers,U,μ,L,count,chart,_,cover,fibers⟩ := elected
  obtain ⟨j,a,_,i,hit,ha⟩ := cover k
  exact ⟨μ j,chart j i,a,ha,hit,(chart j i).physicalGroupNeighborhoodAt_of_fiber b room q a ha imm hf hflag hsite
    (fibers j i a ha)⟩

#print axioms MaterialKernelPatch.fullGroupAt
#print axioms MaterialKernelPatch.fullGroupNeighborhood
#print axioms MaterialKernelPatch.full_group_neighborhood
#print axioms MaterialKernelPatch.physicalGroupNeighborhoodAt
#print axioms MaterialKernelPatch.physicalGroupNeighborhoodAt_of_fiber
#print axioms OriginalRegularSignedGroupRotation.full_physical_groups_at

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
