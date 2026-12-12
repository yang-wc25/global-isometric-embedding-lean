import CriticalEmbedding.Coefficients.NativeMovingGroupSchur
import CriticalEmbedding.SignedPencils.P04.OpenedPhysicalCrossing

/-! The corank-two opening of a continued signed group on the elected
original compression. The transverse coordinates stay inside the
original affine projective plane. The two right vectors and the
three prescribed left stresses are the ones at the elected high node. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03
  CriticalEmbedding.SignedPencils.P04 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace Topology

section Pencil

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X))
private local instance openingFormsGroup : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ
variable (C : W →ₗ[ℝ] E)

local notation "Target" => CubicKernelCoordinates (Module.Dual ℝ C.ker)
local notation "encode" => cubicKernelCoordinatesEquiv (Module.Dual ℝ C.ker)
local notation "operator" => originalDirectionOperator W C

/-- The Riesz representative of evaluation at an original stress
in the Euclidean coordinates of the *dual* stress kernel. -/
def originalOpeningRiesz : C.ker ≃ₗ[ℝ] Target :=
  (Module.evalEquiv ℝ C.ker).trans
    (((encode).arrowCongr (LinearEquiv.refl ℝ ℝ)).trans
      (LinearMap.toContinuousLinearMap.trans
        (InnerProductSpace.toDual ℝ Target).symm.toContinuousLinearEquiv.toLinearEquiv))

theorem originalOpeningRiesz_pair (l : C.ker) (v : Target) :
    ⟪originalOpeningRiesz W C l,v⟫_ℝ=(encode).symm v l := by
  let dual := (((encode).arrowCongr (LinearEquiv.refl ℝ ℝ)) ((Module.evalEquiv ℝ C.ker) l)).toContinuousLinearMap
  calc
    _ = dual v := InnerProductSpace.toDual_symm_apply
    _ = _ := rfl

private theorem read_opening_pair (l : C.ker) (u v : X) :
    ⟪originalOpeningRiesz W C l,operator u v⟫_ℝ=kernelForm W C l u v := by
  rw [originalOpeningRiesz_pair,originalDirectionOperator_apply,LinearEquiv.symm_apply_apply] <;> rfl

private def originalLeftCokernel (u : X) : leftAt W C u →ₗ[ℝ] (operator u).rangeᗮ :=
  ((originalOpeningRiesz W C).toLinearMap.comp (leftAt W C u).subtype).codRestrict _ (by
    intro t
    apply ((operator u).range.mem_orthogonal' _).mpr
    rintro y ⟨v,rfl⟩
    change ⟪originalOpeningRiesz W C (t:C.ker),operator u v⟫_ℝ=0
    rw [read_opening_pair]
    exact DFunLike.congr_fun t.property v)

private theorem openingCokernel_injective (u : X) : Injective (originalLeftCokernel W C u) :=
  fun _ _ h => by
    have hv := congrArg Subtype.val h
    exact Subtype.ext ((originalOpeningRiesz W C).injective hv)

private theorem openingImageTest {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (S : Submodule ℝ E) (e : E ≃ₗ[ℝ] F) (v : E) :
    e v ∈ S.map e.toLinearMap ↔ v ∈ S := by
  constructor
  · rintro ⟨v',hv,eq⟩
    exact e.injective eq ▸ hv
  · exact fun h => ⟨v,h,rfl⟩

private theorem opening_dual_nullity (square : finrank ℝ C.ker=finrank ℝ X) (u : X) :
    finrank ℝ (operator u).ker=finrank ℝ (operator u).rangeᗮ := by
  have codim := (operator u).range.finrank_add_finrank_orthogonal
  have nullity : finrank ℝ (operator u).range + finrank ℝ (operator u).ker = finrank ℝ X :=
    (operator u).toLinearMap.finrank_range_add_finrank_ker
  have dim : finrank ℝ Target=finrank ℝ X := (originalOpeningRiesz W C).symm.finrank_eq.trans square
  omega

/-- Open the true directional pencil with a prescribed pair of right
vectors and prescribed central path of left stresses. All the nearby
operators use the original compression. -/
theorem original_pencil_opening (square : finrank ℝ C.ker=finrank ℝ X) («D» : Submodule ℝ X)
    (u : X) (τ : C.ker) (sign : ℝ) (positive : 0<sign*kernelForm W C τ u u)
    (onto : Surjective (intrinsicTerminalSchur W «D» C u))
    (r₀ : Fin 2 → rightAt W C u) (indR : LinearIndependent ℝ r₀)
    (a c₀ c₁ : leftAt W C u) (indL : LinearIndependent ℝ ![a,c₀]) :
    ∃ (ψ : ℝ×ℝ → «D») (r : ℝ×ℝ → Fin 2 → X) (l : ℝ×ℝ → Fin 2 → Target),
      let direction (y : ℝ×ℝ) := u+(ψ y : X)
      (∀ t,ψ (0,t)=0 ∧ r (0,t)=fun i => (r₀ i : X)) ∧
      (∀ t,l (0,t)=![originalOpeningRiesz W C a.val,
        originalOpeningRiesz W C (c₀+t • c₁ : leftAt W C u).val]) ∧
      ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ψ y ∧
        (∀ i,ContDiffAt ℝ ∞ (fun z => r z i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun z => l z i) y) ∧
        0<sign*kernelForm W C τ (direction y) (direction y) ∧
        (∀ i,r y i∈rightAt W C (direction y)) ∧
        (∀ i,(originalOpeningRiesz W C).symm (l y i)∈leftAt W C (direction y)) ∧
        Surjective (intrinsicTerminalSchur W «D» C (direction y)) ∧
        (y.1≠0 → finrank ℝ (rightAt W C (direction y))=2) := by
  let B₀ := operator u
  let move := (operator).comp «D».subtypeL
  let r' (i : Fin 2) : B₀.ker := ⟨(r₀ i:X),by
    change (r₀ i:X)∈(operator u).ker
    simpa only [originalDirectionOperator_ker] using (r₀ i).property⟩
  have ri : LinearIndependent ℝ r' := LinearIndependent.of_comp B₀.ker.subtype
    (indR.map' (rightAt W C u).subtype (LinearMap.ker_eq_bot.mpr (rightAt W C u).subtype_injective))
  let φ := originalLeftCokernel W C u
  have li : LinearIndependent ℝ ![φ a,φ c₀] := by
    have independent := indL.map' φ (LinearMap.ker_eq_bot.mpr (openingCokernel_injective W C u))
    have eq : φ ∘ ![a,c₀]=![φ a,φ c₀] := funext fun i => by fin_cases i <;> rfl
    exact eq ▸ independent
  obtain ⟨ψ,r,l,startR,startL,opened⟩ := exists_opened_physical_crossing_frames B₀ move
    ((original_schur_normal_onto_iff W C square «D» u).mpr onto) (opening_dual_nullity W C square u)
    r' ri (φ a) (φ c₀) (φ c₁) li
  let direction (y : ℝ×ℝ) := u+(ψ y:X)
  have identity (y : ℝ×ℝ) : B₀+move (ψ y)=operator (direction y) :=
    ((operator).map_add u (ψ y:X)).symm
  have read (v : X) : sign*⟪originalOpeningRiesz W C τ,operator v v⟫_ℝ=sign*kernelForm W C τ v v :=
    congrArg (fun x : ℝ => sign*x) (read_opening_pair W C τ v v)
  have center : direction (0,0)=u := by simp [direction,(startR 0).1]
  have sm := opened.self_of_nhds.1
  have cont : ContinuousAt direction (0,0) := continuousAt_const.add («D».subtypeL.continuousAt.comp sm.continuousAt)
  have cs : Continuous (fun v : X => sign*⟪originalOpeningRiesz W C τ,operator v v⟫_ℝ) :=
    continuous_const.mul (continuous_const.inner ((operator).continuous.clm_apply continuous_id))
  have nearby : ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),0<sign*⟪originalOpeningRiesz W C τ,operator (direction y) (direction y)⟫_ℝ := by
    have h₀ : 0<sign*⟪originalOpeningRiesz W C τ,operator (direction (0,0)) (direction (0,0))⟫_ℝ := by
      rwa [center,read]
    exact (cs.continuousAt.comp cont) (Ioi_mem_nhds h₀)
  refine ⟨ψ,r,l,startR,?_,?_⟩
  · intro t
    rw [startL]
    change ![(φ a).val,(φ c₀+t • φ c₁).val]=![(φ a).val,(φ (c₀+t • c₁)).val]
    rw [φ.map_add,φ.map_smul]
  · filter_upwards [opened,nearby] with y hy hsign
    obtain ⟨smooth,rs,ls,norm,kr,kl,two⟩ := hy
    rw [identity] at norm kr kl two
    rw [read (direction y)] at hsign
    refine ⟨smooth,rs,ls,hsign,?_,?_,(original_schur_normal_onto_iff W C square «D» (direction y)).mp norm,?_⟩
    · intro i
      rw [←originalDirectionOperator_ker W C]
      exact kr i
    · intro i
      apply LinearMap.ext
      intro v
      change kernelForm W C ((originalOpeningRiesz W C).symm (l y i)) (direction y) v=0
      rw [←read_opening_pair,(originalOpeningRiesz W C).apply_symm_apply]
      exact kl i v
    · intro hn
      rw [←originalDirectionOperator_ker W C]
      exact two hn

end Pencil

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
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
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
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "AtMark" t:arg => sprayMark ord (μ t)



section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}


local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

theorem MaterialKernelPatch.RawSignedProgram.rightPair_independent
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (j : G) :
    LinearIndependent ℝ (L.right j w) := by
  let A : Cov →ₗ[ℝ] (Fin (finrank ℝ P.domain) → ℝ) :=
    LinearMap.pi fun h => (P.cubicOperator b (mark₀ w) (finBasis ℝ P.domain h) (L.u j w)).toLinearMap
  let idx (i : Fin 2) : G×Fin 2 := (j,i)
  have inj : Injective idx := fun _ _ eq => by
    have snd := congrArg Prod.snd eq
    exact snd
  have rows := (L.physical w hw).choose_spec
  have ind := rows.2.1.comp idx inj
  have same : L.weakValues w ∘ idx=A ∘ L.right j w := funext fun i => rows.2.2.1 (j,i)
  exact LinearIndependent.of_comp A (same ▸ ind)

/-- The full physical meaning of an ordinary opening of one specified
group and the two elected rows of left coefficients. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryOpeningAt (L : P.RawSignedProgram b q a ha imm F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G) : Prop :=
  let k := k₀ w
  let s := mark₀ w
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  ∃ basis : Basis (Fin 96) ℝ (leftAt W' C' u),
    (∀ i,(basis i:C'.ker)=e ((cubicKernelCoordinatesEquiv (C₀).ker).symm (L.left j w i))) ∧
    ∀ a₀ c₀ c₁ : Fin 96 → ℝ,LinearIndependent ℝ ![a₀,c₀] →
      ∃ (ψ : ℝ×ℝ → Tang) (r : ℝ×ℝ → Fin 2 → Cov) (l : ℝ×ℝ → Fin 2 → Y_at w hx),
        let ξ (y : ℝ×ℝ) := u+(ψ y:Cov)
        let left (y : ℝ×ℝ) (i : Fin 2) := nat ((RieszAt w hx).symm (l y i))
        let right (y : ℝ×ℝ) := (rightAt W' C' (ξ y)).map cot.toLinearMap
        (∀ t,ξ (0,t)=u ∧ r (0,t)=L.right j w) ∧
        (∀ t,(fun i => left (0,t) i)=![nat ((basis.equivFun.symm a₀ : leftAt W' C' u).val),
          nat ((basis.equivFun.symm (c₀+t • c₁) : leftAt W' C' u).val)]) ∧
        ∀ᶠ y in 𝓝 ((0,0):ℝ×ℝ),ContDiffAt ℝ ∞ ψ y ∧
          (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) y) ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) y) ∧
          ξ y∈plane ∧ pivot.read (ξ y)=1 ∧ 0<sign*originalSquare (I := IM) k.1 (cot (ξ y)) (nat τ').val ∧
          (∀ i,cot (r y i)∈right y) ∧
          (∀ η,η∈right y ↔ ∀ t : K,originalPolarRow k.1 (cot (ξ y)) η t.val=0) ∧
          (∀ i η,originalPolarRow k.1 (cot (ξ y)) η (left y i).val=0) ∧
          Surjective (intrinsicTerminalSchur W' Tang C' (ξ y)) ∧
          (y.1≠0 → finrank ℝ (right y)=2)

/-- Reuse the actual high-node group, including both nominated right
directions and the entire identified basis of original left stresses. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource) (j : G)
    (normal : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w))) :
    L.ordinaryOpeningAt w hx j := by
  classical
  let e := AtStress w hx
  let nat := Native w hx
  let cot := Cot w hx
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let u := L.u j w
  let τ' := e ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2)
  let K := NativeKer radius B (materialRawDecode (n := n) w.1.1) k
  let pol := (P.compression_pencil_reads b w.1.1 (mark₀ w) hx imm).choose_spec
  have physical (T : C'.ker) (v v' : Cov) :
      pencilAt W' C' v v' T=originalPolarRow k.1 (cot v) (cot v') (nat T).val := pol.1 T v v'
  have value (v : Cov) : 0<sign*kernelForm W' C' τ' v v ↔ 0<sign*originalSquare (I := IM) k.1 (cot v) (nat τ').val := by
    have h := pol.2.2 (nat τ') v sign
    change 0<sign*kernelForm W' C' (nat.symm (nat τ')) v v ↔ _ at h
    rwa [nat.symm_apply_apply] at h
  have roots := (L.physical w hw).choose_spec.1.2.2 j
  obtain ⟨inPlane,gauge,highSign,_,inRight,basis,atBasis⟩ := roots
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms b P (MarkAt q a)) (C := C₀) F j
  have square : finrank ℝ C'.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  let r₀ (i : Fin 2) : rightAt W' C' u := ⟨_,inRight i⟩
  have ir : LinearIndependent ℝ r₀ := LinearIndependent.of_comp (rightAt W' C' u).subtype (L.rightPair_independent w hw j)
  refine ⟨basis,atBasis,?_⟩
  intro a₀ c₀ c₁ irows
  let rep := basis.equivFun.symm
  have il : LinearIndependent ℝ ![rep a₀,rep c₀] := by
    have eq : rep ∘ ![a₀,c₀]=![rep a₀,rep c₀] := funext fun i => by fin_cases i <;> rfl
    exact eq ▸ (irows.map' rep.toLinearMap (LinearMap.ker_eq_bot.mpr rep.injective))
  obtain ⟨ψ,r,l,start,startL,opened⟩ :=
    original_pencil_opening W' C' square Tang u τ' sign ((value u).mpr highSign) normal
      r₀ ir (rep a₀) (rep c₀) (rep c₁) il
  let riesz := RieszAt w hx
  let ξ (y : ℝ×ℝ) := u+(ψ y:Cov)
  let left (y : ℝ×ℝ) (i : Fin 2) := nat (riesz.symm (l y i))
  let right (y : ℝ×ℝ) := (rightAt W' C' (ξ y)).map cot.toLinearMap
  refine ⟨ψ,r,l,?_,?_,?_⟩
  · intro t
    refine ⟨?_,(start t).2⟩
    simp only [(start t).1,Submodule.coe_zero,add_zero]
  · intro t
    funext i
    change nat (riesz.symm (l (0,t) i))=_
    rw [startL]
    fin_cases i
    · exact congrArg nat (riesz.symm_apply_apply _)
    · change nat (riesz.symm (riesz (rep c₀+t • rep c₁).val))=nat (rep (c₀+t • c₁)).val
      rw [riesz.symm_apply_apply,rep.map_add,rep.map_smul]
  · filter_upwards [opened] with y hy
    obtain ⟨smooth,sr,sl,ysign,rs,ls,ontoH,rank⟩ := hy
    have iv := (ψ y).property
    refine ⟨smooth,sr,sl,plane.add_mem inPlane iv.1,?_,(value _).mp ysign,?_,?_,?_,ontoH,?_⟩
    · change pivot.read (u+(ψ y:Cov))=1
      rw [map_add,show pivot.read (ψ y:Cov)=0 from iv.2,add_zero]
      exact gauge
    · intro i
      exact ⟨r y i,rs i,rfl⟩
    · intro η
      obtain ⟨v,rfl⟩ := cot.surjective η
      have mem : cot v ∈ right y ↔ v ∈ rightAt W' C' (ξ y) :=
        openingImageTest (rightAt W' C' (ξ y)) cot v
      exact mem.trans (pol.2.1 (ξ y) v)
    · intro i η
      obtain ⟨v,rfl⟩ := cot.surjective η
      let l' := riesz.symm (l y i)
      have h : (kernelForm W' C').flip (ξ y) l'=0 := ls i
      exact (physical l' (ξ y) v).symm.trans (DFunLike.congr_fun h v)
    · intro notZero
      exact ((rightAt W' C' (ξ y)).equivMapOfInjective cot.toLinearMap cot.injective).finrank_eq.symm.trans (rank notZero)

/-- In particular all groups have their prescribed ordinary opening at
every mark in one open neighborhood of the elected high group. -/
theorem MaterialKernelPatch.RawSignedProgram.ordinary_opening_window
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) :
    ∃ O : Set Z,IsOpen O ∧ ((q,a),cubicKernelCoordinatesEquiv (C₀).ker τ)∈O ∧ O⊆L.region ∧
      ∀ w∈O,∃ hx : w.1∈P.rawSource,∀ j,L.ordinaryOpeningAt w hx j := by
  obtain ⟨O,opened,center,sub,epi⟩ := L.regular_schur_window width spray hf hflag hsite
  refine ⟨O,opened,center,sub,?_⟩
  intro w hw
  obtain ⟨hx,normals⟩ := epi w hw
  exact ⟨hx,fun j => L.ordinary_opening_of_schur w (sub hw) hx j (normals j).1⟩

end Program
end MaterialPatchProofs

#print axioms originalOpeningRiesz_pair
#print axioms MaterialKernelPatch.RawSignedProgram.rightPair_independent
#print axioms original_pencil_opening
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_of_schur
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_opening_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
