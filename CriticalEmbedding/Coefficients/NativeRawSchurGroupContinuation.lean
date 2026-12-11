import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField

/-! Continue all signed Schur groups over the actual rotation, material
mark and tested stress. Choosing the lifts on operator space makes every
group coordinate constant along each fixed zeroth-reading fiber. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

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
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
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

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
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
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance varyingGroupFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

/-- Exact invariance of the numerical group data at equal zeroth
material readings. The stress coefficient is held fixed in the
original ordered frame. The admissible window has the same invariance
relative to the elected raw chart. -/
def MaterialKernelPatch.fixedValueGroupData {K : Type*} (U : Set ((Parameter×ChartSpace)×K))
    (u : G → (Parameter×ChartSpace)×K → Cov) (r : G → (Parameter×ChartSpace)×K → Fin 2 → Cov)
    (l : G → (Parameter×ChartSpace)×K → Fin 96 → K) : Prop :=
  ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
    (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0 =
      materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
    ∀ v,let c := ((p,x),v); let c' := ((p',x),v)
        (c∈U ↔ c'∈U) ∧ ∀ j,u j c=u j c' ∧ r j c=r j c' ∧ l j c=l j c'

/-- The conclusions concern the true compressed kernel at the new
rotation, including its entire ordered left basis. -/
def MaterialKernelPatch.rawSchurGroupAt (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (v : CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
    (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
    (u : G → Cov) (r : G → Fin 2 → Cov) (l : G → Fin 96 → CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm))) : Prop :=
  let s := MarkAt p x
  let k := sprayMark ord (μ x)
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let native := P.nativeStressAtMark b p x hx imm
  let cot := P.cotangentReindex s (P.within_support (materialRawDecode p,x) hx)
  LinearIndependent ℝ (fun i : G×Fin 96 => native (e (enc.symm (l i.1 i.2)))) ∧
    (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
      (Stress.referenceNormalSprayStressQuadratic IM M k.1) (native Q).val (cot v₁) (cot v₂)) ∧
    ∀ j,u j∈plane ∧ pivot.read (u j)=1 ∧
      0<sign*originalSquare (I := IM) k.1 (cot (u j)) (native (e (enc.symm v))).val ∧
      finrank ℝ (rightAt W' C' (u j))=96 ∧ (∀ i,r j i∈rightAt W' C' (u j)) ∧
      ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j)),∀ i,(basis i:C'.ker)=e (enc.symm (l j i))

/-- The implicit-function selection is made on the space of pencil
operators before composition with the actual raw and material map.
This gives equality along zeroth-value fibers of every continued row,
without prescribing any first derivative of the rotation. -/
theorem MaterialKernelPatch.raw_signed_group_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      let center : Zraw C₀ := ((q,a),enc τ)
      ∃ (U : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
        (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen U ∧ center∈U ∧ P.fixedValueGroupData U u r l ∧
          (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
            ∀ i,l j center i=enc ((F.mark j).leftVector i)) ∧
          (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
            ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) ∧
          ∀ w∈U,∃ hx : w.1∈P.rawSource,P.rawSchurGroupAt b q a ha w.1.1 w.1.2 hx imm w.2
            sign plane pivot (fun j => u j w) (fun j => r j w) (fun j => l j w) := by
  intro C₀ enc W₀ onto τ sign plane pivot F center
  let first : G := ⟨0,Nat.div_pos room (by decide)⟩
  have square := RegularSignedGroupFamily.square_at_group (W := W₀) (C := C₀) F first
  obtain ⟨A,sA,atA,actual,fixed⟩ := P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  let E := Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
  let op₀ : E := originalDirectionOperator W₀ C₀
  obtain ⟨V,u,r,l,openV,base,_,init,ss,groups⟩ :=
    RegularSignedGroupFamily.signed_neighborhood (W := W₀) (C := C₀) F square
      (id : E → E) op₀ univ isOpen_univ (mem_univ _) contDiffOn_id rfl
  let read (w : Zraw C₀) := (A w.1,w.2)
  let domain : Set (Zraw C₀) := P.rawSource ×ˢ univ
  have openD : IsOpen domain := P.raw_submersion.1.prod isOpen_univ
  have smRead : ContDiffOn ℝ ∞ read domain :=
    (sA.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd
  let U := domain ∩ read ⁻¹' V
  have openU : IsOpen U := smRead.continuousOn.isOpen_inter_preimage openD openV
  have middle : read center=(op₀,enc τ) := Prod.ext atA rfl
  have hcenter : center∈U := ⟨⟨ha,mem_univ _⟩,middle.symm ▸ base⟩
  have pull {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (h : E×CubicKernelCoordinates C₀.ker → H)
      (smooth : ContDiffOn ℝ ∞ h V) : ContDiffOn ℝ ∞ (h ∘ read) U :=
    smooth.comp (smRead.mono inter_subset_left) (fun _ hw => hw.2)
  refine ⟨U,fun j => u j ∘ read,fun j => r j ∘ read,fun j => l j ∘ read,openU,hcenter,?_,?_,?_,?_⟩
  · intro p p' x hp hp' same v c c'
    have eq : read c=read c' := Prod.ext (fixed p p' x hp hp' same) rfl
    refine ⟨⟨fun h => ⟨⟨hp',mem_univ _⟩,eq ▸ h.2⟩,
      fun h => ⟨⟨hp,mem_univ _⟩,eq.symm ▸ h.2⟩⟩,?_⟩
    exact fun j => ⟨congrArg (u j) eq,congrArg (r j) eq,congrArg (l j) eq⟩
  · intro j
    simpa only [Function.comp_apply,middle] using init j
  · intro j
    exact ⟨pull _ (ss j).1,fun i => pull _ ((ss j).2.1 i),fun i => pull _ ((ss j).2.2 i)⟩
  · intro w hw
    have hx : w.1∈P.rawSource := hw.1.1
    refine ⟨hx,?_⟩
    intro s k C' W' e enc' native cot
    obtain ⟨polar,_,signed⟩ := (P.compression_pencil_reads b w.1.1 s hx imm).choose_spec
    obtain ⟨ind,rows⟩ := groups (read w) hw.2
    let fwd := enc.symm.trans (e.trans native)
    have indNative := ind.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective)
    refine ⟨indNative,polar,?_⟩
    intro j
    obtain ⟨inPlane,unit,positive,corank,right,basis,repr⟩ := rows j
    let u' := u j (read w)
    let T := A w.1 u'
    obtain ⟨kerEq,eval⟩ := actual w.1.1 w.1.2 hx u'
    have value (η : Cov) (Q : C₀.ker) :
        (cubicKernelCoordinatesEquiv _).symm (T η) Q=pencilAt W' C' u' η (e Q) := eval η Q
    have actualSign : 0<sign*kernelForm W' C' (e (enc.symm w.2)) u' u' := value u' (enc.symm w.2) ▸ positive
    refine ⟨inPlane,unit,?_,kerEq ▸ corank,fun i => kerEq ▸ right i,?_⟩
    · exact (signed (native (e (enc.symm w.2))) u' sign).mp (by simpa only [native.symm_apply_apply] using actualSign)
    · have relate (Q : C₀.ker) : Q∈(signedLeftReading T).ker ↔ e Q∈leftAt W' C' u' := by
        constructor
        · intro h
          change (kernelForm W' C').flip u' (e Q)=0
          apply LinearMap.ext
          intro η
          exact (value η Q).symm.trans (DFunLike.congr_fun (show signedLeftReading T Q=0 from h) η)
        · intro h
          change signedLeftReading T Q=0
          apply LinearMap.ext
          intro η
          exact (value η Q).trans (DFunLike.congr_fun (show (kernelForm W' C').flip u' (e Q)=0 from h) η)
      obtain ⟨out,back⟩ := basis_of_left_equivalence e (signedLeftReading T).ker (leftAt W' C' u') basis relate
      exact ⟨out,fun i => (back i).trans (congrArg e (repr i))⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.raw_signed_group_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
