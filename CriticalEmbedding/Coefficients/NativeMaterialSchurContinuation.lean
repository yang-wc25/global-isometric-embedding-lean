import CriticalEmbedding.Coefficients.NativeGaugedSchurSource
import CriticalEmbedding.Coefficients.NativeSchurGroupContinuation

/-! The varying pencil is expressed in the dual coordinates of the
original compressed kernel at the marked center. At every other
material point the resulting operator has exactly the physical right
kernel there. -/

noncomputable section
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section PackedPencil

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]

local notation "ScalarForm" => LinearMap.BilinForm ℝ X
local notation "Out" => CubicKernelCoordinates (Module.Dual ℝ K)
local notation "read" => cubicKernelCoordinatesEquiv (Module.Dual ℝ K)

private def directionOfFrame (F : K →ₗ[ℝ] ScalarForm) : X →L[ℝ] (X →L[ℝ] Out) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => ((read).toLinearMap.comp (F.flip u).flip).toContinuousLinearMap
      map_add' := fun u v => by
        ext1 w
        change read ((F.flip (u+v)).flip w)=read ((F.flip u).flip w)+read ((F.flip v).flip w)
        rw [←map_add]
        congr 1
        ext t
        exact DFunLike.congr_fun ((F t).map_add u v) w
      map_smul' := fun r u => by
        ext1 w
        change read ((F.flip (r • u)).flip w)=r • read ((F.flip u).flip w)
        rw [←map_smul]
        congr 1
        ext t
        exact DFunLike.congr_fun ((F t).map_smul r u) w }

private def frameDirectionReader :
    CubicKernelCoordinates (K →ₗ[ℝ] ScalarForm) →L[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
  let e := cubicKernelCoordinatesEquiv (K →ₗ[ℝ] ScalarForm)
  let raw : (K →ₗ[ℝ] ScalarForm) →ₗ[ℝ] (X →L[ℝ] (X →L[ℝ] Out)) :=
    { toFun := directionOfFrame
      map_add' := fun a b => by
        ext1 u
        ext1 v
        change read (((a+b).flip u).flip v)=read ((a.flip u).flip v)+read ((b.flip u).flip v)
        rw [←map_add] <;> rfl
      map_smul' := fun r a => by
        ext1 u
        ext1 v
        change read (((r • a).flip u).flip v)=r • read ((a.flip u).flip v)
        rw [←map_smul] <;> rfl }
  (raw.comp e.symm.toLinearMap).toContinuousLinearMap

private theorem frameDirectionReader_apply (F : K →ₗ[ℝ] ScalarForm) (u v : X) :
    frameDirectionReader (X := X) (K := K) (cubicKernelCoordinatesEquiv _ F) u v=read ((F.flip u).flip v) := by
  change read (((((cubicKernelCoordinatesEquiv (K →ₗ[ℝ] ScalarForm)).symm (cubicKernelCoordinatesEquiv _ F)).flip u).flip) v)=_
  rw [LinearEquiv.symm_apply_apply]

end PackedPencil

private theorem smoothComposedCoordinates {Z A B E : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (embed : Z → B →ₗ[ℝ] E) (rep : Z → A →ₗ[ℝ] B) (x : Z)
    (emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x)
    (rp : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (rep w)) x) :
    ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ ((embed w).comp (rep w))) x := by
  apply coord_map_of_basis (fun w => (embed w).comp (rep w)) x
  intro i
  exact coord_map_apply embed (fun w => rep w (finBasis ℝ A i)) x emb
    (coord_map_apply rep (fun _ => finBasis ℝ A i) x rp contDiffAt_const)

private theorem zeroInDualCoordinates {A B E : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup E] [Module ℝ E] (enc : Module.Dual ℝ A ≃ₗ[ℝ] E)
    (p : A → B) (onto : Surjective p) (y : E) (g : Module.Dual ℝ B)
    (evaluates : ∀ a, enc.symm y a = g (p a)) : y = 0 ↔ g = 0 := by
  constructor
  · intro hy
    apply LinearMap.ext
    intro b
    obtain ⟨a,rfl⟩ := onto b
    rw [← evaluates, hy, map_zero] <;> rfl
  · intro hg
    apply enc.symm.injective
    rw [map_zero]
    apply LinearMap.ext
    intro a
    rw [evaluates, hg] <;> rfl

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

private theorem kernelInDualCoordinates {X A B E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (enc : Module.Dual ℝ A ≃ₗ[ℝ] E) (p : A → B) (onto : Surjective p)
    (F : X →L[ℝ] E) (g : X →ₗ[ℝ] Module.Dual ℝ B)
    (evaluates : ∀ v a,enc.symm (F v) a=g v (p a)) : F.ker=g.ker := by
  apply Submodule.ext
  exact fun v => zeroInDualCoordinates enc p onto (F v) (g v) (evaluates v)

private theorem continueInActualKernels {X E J Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E)
    {hC : Surjective C} {τ : C.ker} {sign : ℝ} {plane P : Submodule ℝ X}
    {pivot : CubicWitnessPivot X ℝ} {β : J → X} {mask : J → ℝ} {n : ℕ}
    (F : RegularSignedGroupFamily W C hC τ sign plane P pivot β mask n)
    (square : finrank ℝ C.ker=finrank ℝ X)
    (A : Z → X →L[ℝ] (X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C.ker)))
    (a : Z) (U : Set Z) (openU : IsOpen U) (ha : a∈U)
    (smooth : ContDiffOn ℝ ∞ A U) (base : A a=originalDirectionOperator W C)
    (guard : Fin (n/(17*96)) → Set (Z × X)) (op : ∀ j,IsOpen (guard j))
    (center : ∀ j,(a,(F.mark j).u)∈guard j)
    (ker : ∀ x,x∈U → X → Submodule ℝ X) (eq : ∀ x (hx : x∈U) u,(A x u).ker=ker x hx u) :
    ∃ (V : Set Z) (u : Fin (n/(17*96)) → Z → X) (right : Fin (n/(17*96)) → Z → Fin 2 → X),
      IsOpen V ∧ a∈V ∧ (∀ x∈V,x∈U) ∧
      ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
        ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
        ∀ (x : Z) (_ : x∈V),(x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
          ∃ h : x∈U,finrank ℝ (ker x h (u j x))=96 ∧ ∀ i,right j x i∈ker x h (u j x) := by
  obtain ⟨V,u,r,hV,hV₀,sub,rows⟩ := RegularSignedGroupFamily.continue_all (W := W) (C := C)
    F square A a U openU ha smooth base guard op center
  refine ⟨V,u,r,hV,hV₀,fun _ hx => sub hx,?_⟩
  intro j
  obtain ⟨uj,rj,su,sr,near⟩ := rows j
  refine ⟨uj,rj,su,sr,?_⟩
  intro x hx
  obtain ⟨adm,planeMem,unit,rank,membership⟩ := near x hx
  refine ⟨adm,planeMem,unit,sub hx,?_⟩
  rw [←eq x (sub hx) (u j x)]
  exact ⟨rank,membership⟩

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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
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
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "AtComp" x:arg hx:arg imm:arg =>
  P.cubicCompression b (x).1.1 (P.augmentedMark x) (P.within_support (materialRawDecode (n := n) (x).1.1,(x).2.1) (hx).1) imm

/-- Identify the whole family with a pencil of ordinary operators in
the fixed dual coordinates of its central kernel. The two input
covectors and the ordered original stress frame are unchanged by this
reindexing. -/
theorem MaterialKernelPatch.augmented_direction_family {d₀ : ℕ} (x₀ : P.schurAugmentedSource d₀)
    (h₀ : x₀∈P.augmentedDomain d₀) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s₀ := P.augmentedMark x₀
    let W₀ := Forms b P s₀
    let C₀ := AtComp x₀ h₀ imm
    let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
    ∃ A : P.schurAugmentedSource d₀ → Cov →L[ℝ] (Cov →L[ℝ] Y),
      ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) ∧ A x₀=originalDirectionOperator W₀ C₀ ∧
      ∀ (x : P.schurAugmentedSource d₀) (hx : x∈P.augmentedDomain d₀),
        let s := P.augmentedMark x
        let C' := AtComp x hx imm
        let e := P.augmentedKernelEquiv b x hx imm
        let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
        ∀ u : Cov,(A x u).ker=rightAt (Forms b P s) C' u ∧
          ∀ (v : Cov) (Q : C₀.ker),(cubicKernelCoordinatesEquiv _).symm (A x u v) Q=
            pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
  intro s₀ W₀ C₀ Y
  let hs := P.within_support (materialRawDecode (n := n) x₀.1.1,x₀.2.1) h₀.1
  let e₀ := P.augmentedKernelEquiv b x₀ h₀ imm
  let χ := P.augmentedSchurReadout b x₀ h₀ imm
  let J := cubicKernelCoordinatesEquiv (C₀.ker →ₗ[ℝ] W₀)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let embed (x : P.schurAugmentedSource d₀) := P.movingSchurEmbedding b s₀ hs (P.augmentedMark x)
  let rep (x : P.schurAugmentedSource d₀) : C₀.ker →ₗ[ℝ] W₀ := J.symm (χ x).2.1
  let T (x : P.schurAugmentedSource d₀) := (embed x).comp (rep x)
  let A (x : P.schurAugmentedSource d₀) :=
    frameDirectionReader (X := Cov) (K := C₀.ker) (cubicKernelCoordinatesEquiv _ (T x))
  have read (x) (u v : Cov) : A x u v=enc (((T x).flip u).flip v) :=
    frameDirectionReader_apply (T x) u v
  have smχ := (P.augmentedSchurReadout_regular b x₀ h₀ imm).1
  have smooth : ContDiffOn ℝ ∞ A (P.augmentedDomain d₀) := by
    intro x hx
    have hc := smχ.contDiffAt ((P.augmentedDomain_open d₀).mem_nhds hx)
    have arg : ContDiffAt ℝ ∞ (P.augmentedMark (G := d₀)) x := hc.fst
    have emb : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (embed w)) x :=
      (P.movingSchurEmbedding_smooth b s₀ hs hf hflag hsite (P.augmentedMark x)
        (P.within_support (materialRawDecode (n := n) x.1.1,x.2.1) hx.1)).comp x arg
    have rp : ContDiffAt ℝ ∞ (fun w => J (rep w)) x := by
      simpa only [rep,J.apply_symm_apply] using hc.snd.fst
    have st : ContDiffAt ℝ ∞ (fun w => cubicKernelCoordinatesEquiv _ (T w)) x :=
      smoothComposedCoordinates embed rep x emb rp
    exact ((frameDirectionReader (X := Cov) (K := C₀.ker)).contDiff.contDiffAt.comp x st).contDiffWithinAt
  have baseRep : rep x₀=C₀.ker.subtype := by
    change J.symm (P.augmentedSchurReadout b x₀ h₀ imm x₀).2.1=_
    rw [P.augmentedSchurReadout_center b x₀ h₀ imm]
    exact J.symm_apply_apply _
  have baseT : T x₀=W₀.subtype.comp C₀.ker.subtype := by
    change (P.movingSchurEmbedding b s₀ hs s₀).comp (rep x₀)=_
    rw [P.movingSchurEmbedding_center,baseRep]
  have center : A x₀=originalDirectionOperator W₀ C₀ := by
    ext1 u
    ext1 v
    rw [read,baseT,originalDirectionOperator_apply] <;> rfl
  refine ⟨A,smooth,center,?_⟩
  intro x hx s C' e e₀' u
  have col : (Forms b P s).subtype.comp ((P.augmentedGaugeFrame b x hx).comp e₀.symm.toLinearMap)=T x :=
    P.augmentedSchurReadout_column b x₀ h₀ imm x hx
  have evaluates (Q : C₀.ker) (v : Cov) :
      enc.symm (A x u v) Q=pencilAt (Forms b P s) C' u v (e (e₀.symm Q)) := by
    rw [read,enc.symm_apply_apply,←col] <;> rfl
  refine ⟨?_,fun v Q => evaluates Q v⟩
  exact kernelInDualCoordinates enc (fun Q => e (e₀.symm Q))
    (e.surjective.comp e₀.symm.surjective) (A x u)
    (pencilAt (Forms b P s) C' u) (fun v Q => evaluates Q v)

private def MaterialKernelPatch.fixedRotationMark (q : Parameter) (v : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(v,0))

private theorem MaterialKernelPatch.fixedRotationMark_in (q : Parameter) (v : ChartSpace) (h : (q,v)∈P.rawSource) :
    P.fixedRotationMark q v∈P.augmentedDomain 0 :=
  ⟨h,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

/-- Preserve the elected raw rotation while the material mark moves.
The velocity at each new material point is read from that same raw
rotation. Every continued right direction is a member of the true
compressed right kernel there. -/
theorem MaterialKernelPatch.continue_regular_groups_on_material
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s (x : ChartSpace) := (x,(P.rawRead (q,x)).2)
    let C₀ := P.cubicCompression b q (s a) (P.within_support (materialRawDecode (n := n) q,a) ha) imm
    let W₀ := Forms b P (s a)
    finrank ℝ C₀.ker=finrank ℝ Cov →
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov)
      (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (s a)) pivot (P.cubicBeta (s a)) (P.cubicMask (s a)) n)
      (guard : Fin (n/(17*96)) → Set (ChartSpace × Cov)),
      (∀ j,IsOpen (guard j)) → (∀ j,(a,(F.mark j).u)∈guard j) →
      ∃ (V : Set ChartSpace) (u : Fin (n/(17*96)) → ChartSpace → Cov)
        (right : Fin (n/(17*96)) → ChartSpace → Fin 2 → Cov),
        IsOpen V ∧ a∈V ∧ (∀ x∈V,(q,x)∈P.rawSource) ∧
        ∀ j,u j a=(F.mark j).u ∧ (∀ i,right j a i=((F.mark j).rightPair i).val) ∧
          ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun x => right j x i) V) ∧
          ∀ (x : ChartSpace) (hx : x∈V), (x,u j x)∈guard j ∧ u j x∈plane ∧ pivot.read (u j x)=1 ∧
            ∃ h : (q,x)∈P.rawSource,
              let C' := P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm
              finrank ℝ (rightAt (Forms b P (s x)) C' (u j x))=96 ∧
                ∀ i,right j x i∈rightAt (Forms b P (s x)) C' (u j x) := by
  intro s C₀ W₀ square onto τ sign plane pivot F guard op center
  let inc := P.fixedRotationMark q
  have here := P.fixedRotationMark_in q a ha
  refine Exists.elim (P.augmented_direction_family b (inc a) here imm hf hflag hsite) ?_
  intro A cert
  let U := {v : ChartSpace | (q,v)∈P.rawSource}
  have openU : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc := (contDiff_const.prodMk contDiff_const).prodMk (contDiff_id.prodMk contDiff_const)
  have sA : ContDiffOn ℝ ∞ (A ∘ inc) U := cert.1.comp sm.contDiffOn (fun v hv => P.fixedRotationMark_in q v hv)
  exact continueInActualKernels W₀ C₀ F square (A ∘ inc) a U openU ha sA cert.2.1 guard op center
    (fun x h u => rightAt (Forms b P (s x))
      (P.cubicCompression b q (s x) (P.within_support (materialRawDecode (n := n) q,x) h) imm) u)
    (fun x h u => (cert.2.2 (inc x) (P.fixedRotationMark_in q x h) u).1)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.augmented_direction_family
#print axioms MaterialKernelPatch.continue_regular_groups_on_material

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
