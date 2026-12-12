import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeMaterialSchurContinuation
import CriticalEmbedding.Coefficients.NativeElectedKernelPencil
import CriticalEmbedding.Coefficients.NativeElectedSchurGroups

/-! Continuity of the complete elected left bases and of both signs
in the physical mark and the tested stress. All compressed operators
are those of the fixed rotation in the elected material chart. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

section BasisTransfer

variable {A B ι : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

theorem basis_of_left_equivalence (e : A ≃ₗ[ℝ] B) (L : Submodule ℝ A) (R : Submodule ℝ B)
    (b : Basis ι ℝ L) (members : ∀ x,x∈L ↔ e x∈R) :
    ∃ c : Basis ι ℝ R,∀ i,(c i:B)=e (b i:A) := by
  have hit : L.map e.toLinearMap=R := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y,hy,eq⟩
      exact (members x).mp (e.injective eq ▸ hy)
    · intro h
      exact ⟨x,(members x).mpr h,rfl⟩
  let F := (L.equivMapOfInjective e.toLinearMap e.injective).trans (LinearEquiv.ofEq _ _ hit)
  refine ⟨b.map F,?_⟩
  intro i
  rw [Basis.map_apply] <;> rfl

end BasisTransfer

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
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

def MaterialKernelPatch.signedMarkInput (q : Parameter) (x : ChartSpace) : P.schurAugmentedSource 0 :=
  ((q,ContinuousLinearMap.id ℝ _),(x,0))

theorem MaterialKernelPatch.signedMarkInput_in (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    P.signedMarkInput q x∈P.augmentedDomain 0 := ⟨hx,⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩⟩

/-- The coefficient chart uses the very same ordered stress basis at
both material points. The actual compressed kernel at the new mark is
its entire codomain. -/
def MaterialKernelPatch.stress_between_marks (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (x : ChartSpace) (hx : (q,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q a ha imm).ker ≃ₗ[ℝ] (AtCompression q x hx imm).ker :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).symm.trans
    (P.augmentedKernelEquiv b (P.signedMarkInput q x) (P.signedMarkInput_in q x hx) imm)

theorem MaterialKernelPatch.stress_between_marks_refl (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q a ha imm).ker) :
    P.stress_between_marks b q a ha a ha imm Q=Q :=
  (P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm).apply_symm_apply Q

/-- Fix the original stress identification as a function of the
material mark. In particular the center of a stress neighborhood and
its reading at that center use exactly the same identification. -/
def MaterialKernelPatch.nativeStressAtMark (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (AtCompression q x hx imm).ker ≃ₗ[ℝ] NativeKer radius B (materialRawDecode q) (sprayMark ord (μ x)) :=
  (P.compression_pencil_reads b q (MarkAt q x) hx imm).choose

def MaterialKernelPatch.electedFamilyNeighborhood
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    {onto : Surjective (AtCompression q a ha imm)} {τ : (AtCompression q a ha imm).ker} {sign : ℝ}
    {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign
      plane (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n) : Prop :=
      let C₀ := AtCompression q a ha imm
      let encode := cubicKernelCoordinatesEquiv C₀.ker
      let Z := ChartSpace × CubicKernelCoordinates C₀.ker
      let center := (a,encode τ)
      ∃ (V : Set Z) (u : G → Z → Cov) (r : G → Z → Fin 2 → Cov) (l : G → Z → Fin 96 → CubicKernelCoordinates C₀.ker),
        IsOpen V ∧ center∈V ∧
        (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
          ∀ i,l j center i=encode ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧
        ∀ w∈V,∃ hx : (q,w.1)∈P.rawSource,
          let s := MarkAt q w.1
          let k := sprayMark ord (μ w.1)
          let C' := AtCompression q w.1 hx imm
          let W' := Forms b P s
          let e := P.stress_between_marks b q a ha w.1 hx imm
          let cot := P.cotangentReindex s (P.within_support (materialRawDecode q,w.1) hx)
          let native := P.nativeStressAtMark b q w.1 hx imm
          LinearIndependent ℝ (fun i : G×Fin 96 => native (e (encode.symm (l i.1 w i.2)))) ∧
          (∀ Q v₁ v₂,pencilAt W' C' v₁ v₂ Q=HeldPencil.bilinear
            (Stress.referenceNormalSprayStressQuadratic IM M k.1) (native Q).val (cot v₁) (cot v₂)) ∧
          ∀ j,u j w∈plane ∧ pivot.read (u j w)=1 ∧
            0<sign*originalSquare (I := IM) k.1 (cot (u j w)) (native (e (encode.symm w.2))).val ∧
            finrank ℝ (rightAt W' C' (u j w))=96 ∧ (∀ i,r j w i∈rightAt W' C' (u j w)) ∧
            ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' (u j w)),∀ i,(basis i:C'.ker)=e (encode.symm (l j w i))

/-- The parameter neighborhood varies both the real material mark and
the stress being tested. On that neighborhood the actual material
quadratic reading has the prescribed sign, and every left tensor in
every continued basis belongs to the true compressed kernel. -/
theorem MaterialKernelPatch.signed_material_neighborhood
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let encode := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      P.electedFamilyNeighborhood b q a ha imm F := by
  intro C₀ encode W₀ onto τ sign plane pivot F
  let first : G := ⟨0,Nat.div_pos room (by decide)⟩
  have square := RegularSignedGroupFamily.square_at_group (W := W₀) (C := C₀) F first
  let inc := P.signedMarkInput q
  have source := P.signedMarkInput_in q a ha
  obtain ⟨A,sA,atA,actual⟩ := P.augmented_direction_family b (inc a) source imm hf hflag hsite
  let U := {x : ChartSpace | (q,x)∈P.rawSource}
  have op : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have sm : ContDiff ℝ ∞ inc := (contDiff_const.prodMk contDiff_const).prodMk (contDiff_id.prodMk contDiff_const)
  have readSmooth : ContDiffOn ℝ ∞ (A ∘ inc) U := sA.comp sm.contDiffOn (fun x hx => P.signedMarkInput_in q x hx)
  obtain ⟨V,u,r,l,openV,mem,sub,init,smooth,«on»⟩ :=
    RegularSignedGroupFamily.signed_neighborhood (W := W₀) (C := C₀) F square (A ∘ inc) a U op ha readSmooth atA
  refine ⟨V,u,r,l,openV,mem,init,smooth,?_⟩
  intro w hw
  have hx : (q,w.1)∈P.rawSource := (sub hw).1
  refine ⟨hx,?_⟩
  intro s k C' W' e cot native
  obtain ⟨polar,_,signed⟩ := (P.compression_pencil_reads b q s hx imm).choose_spec
  obtain ⟨ind,groups⟩ := «on» w hw
  let fwd := encode.symm.trans (e.trans native)
  have indNative := ind.map' fwd.toLinearMap (LinearMap.ker_eq_bot.mpr fwd.injective)
  refine ⟨indNative,polar,?_⟩
  intro j
  obtain ⟨inPlane,unit,positive,corank,right,basis,repr⟩ := groups j
  obtain ⟨kerEq,eval⟩ := actual (inc w.1) (P.signedMarkInput_in q w.1 hx) (u j w)
  have value (η : Cov) (Q : C₀.ker) :
      (cubicKernelCoordinatesEquiv _).symm (A (inc w.1) (u j w) η) Q=
        pencilAt W' C' (u j w) η (e Q) := eval η Q
  have actualSign : 0<sign*kernelForm W' C' (e (encode.symm w.2)) (u j w) (u j w) := by
    have eq := value (u j w) (encode.symm w.2)
    exact eq ▸ positive
  refine ⟨inPlane,unit,?_,?_,?_,?_⟩
  · have rawSign := (signed (native (e (encode.symm w.2))) (u j w) sign).mp
    exact rawSign (by simpa only [native.symm_apply_apply] using actualSign)
  · rw [←kerEq]
    exact corank
  · intro i
    rw [←kerEq]
    exact right i
  · let T := A (inc w.1) (u j w)
    have relate (Q : C₀.ker) : Q∈(signedLeftReading T).ker ↔ e Q∈leftAt W' C' (u j w) := by
      constructor
      · intro h
        change (kernelForm W' C').flip (u j w) (e Q)=0
        apply LinearMap.ext
        intro η
        exact (value η Q).symm.trans
          (DFunLike.congr_fun (show signedLeftReading T Q=0 from h) η)
      · intro h
        change signedLeftReading T Q=0
        apply LinearMap.ext
        intro η
        exact (value η Q).trans (DFunLike.congr_fun (show (kernelForm W' C').flip (u j w) (e Q)=0 from h) η)
    obtain ⟨out,rows⟩ := basis_of_left_equivalence e (signedLeftReading T).ker (leftAt W' C' (u j w)) basis relate
    exact ⟨out,fun i => (rows i).trans (congrArg e (repr i))⟩

/-- At the named original fiber, each nonzero material stress and
either sign are tested before choosing the plane and all its groups. -/
def MaterialKernelPatch.signedNeighborhoodAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Prop :=
  let s := MarkAt q a
  let C₀ := AtCompression q a ha imm
  let native := P.nativeStressAtMark b q a ha imm
  ∀ σ : NativeKer radius B (materialRawDecode q) (sprayMark ord (μ a)),σ≠0 →
    ∀ sign : ℝ,sign=1 ∨ sign= -1 →
      ∃ (onto : Surjective C₀) (plane : Submodule ℝ Cov) (j : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ family : RegularSignedGroupFamily (Forms b P s) C₀ onto (native.symm σ) sign plane
          (Reg s) (originalMaterialPivot j) (P.cubicBeta s) (P.cubicMask s) n,
          P.electedFamilyNeighborhood b q a ha imm family

theorem MaterialKernelPatch.signedNeighborhoodAt_of_fiber
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (fiber : P.regularSignedGroupFiber b imm q (MarkAt q a) ha) :
    P.signedNeighborhoodAt b q a ha imm := by
  intro s C₀ native σ hσ sign hs
  have ht : native.symm σ≠0 := fun h => hσ (native.symm.injective (h.trans native.symm.map_zero.symm))
  obtain ⟨onto,all⟩ := fiber
  obtain ⟨plane,j,dim,⟨family⟩⟩ := all (native.symm σ) ht sign hs
  exact ⟨onto,plane,j,dim,family,
    P.signed_material_neighborhood b room q a ha imm hf hflag hsite onto (native.symm σ)
      sign plane (originalMaterialPivot j) family⟩

end MaterialPatchProofs

/-- At every original material mark one of the elected charts carries
these neighborhoods for all nonzero physical stresses. The base
point, radius, rotation, and velocity are those of the elected fiber. -/
theorem OriginalRegularSignedGroupRotation.material_neighborhood_at
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter) (room : 17*96≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q)
    (k : PaidMark n M lo hi) :
    ∃ (μ : ChartSpace → UnitMark) (P : Patch ord radius B μ) (a : ChartSpace) (ha : (q,a)∈P.rawSource),
      sprayMark ord (μ a)=k ∧ P.signedNeighborhoodAt b q a ha imm := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,fibers⟩ := elected
  obtain ⟨j,a,_,i,hit,ha⟩ := cover k
  exact ⟨μ j,chart j i,a,ha,hit,(chart j i).signedNeighborhoodAt_of_fiber b room q a ha imm hf hflag hsite
    (fibers j i a ha)⟩

#print axioms OriginalRegularSignedGroupRotation.material_neighborhood_at
#print axioms MaterialKernelPatch.stress_between_marks
#print axioms MaterialKernelPatch.signed_material_neighborhood

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
