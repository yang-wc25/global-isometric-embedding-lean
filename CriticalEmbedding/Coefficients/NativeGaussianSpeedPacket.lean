import CriticalEmbedding.Coefficients.NativeGaussianJointPacket

/-! The angular derivative of the original held and weak output on the polarized material tangent. -/

noncomputable section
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

local notation "Paid" => Fin («D».beforePulse+1) → ℝ
local notation "Obs" => (Paid × Amb)
local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm

local notation:max "Slow" r:arg => (fun x => dotProduct (fun j => ((r j : ℤ) : ℝ)) (masterSlowMap axis raw x))
local notation "Master" => sprayMasterRow z
local notation "Target" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))

/-- The full original left tensor in unordered primitive coordinates.
Both its moving graph and the signed frame slot are allowed to vary. -/
def MaterialKernelPatch.gaussianLeftPrimitive
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter×ChartSpace) (l : CubicKernelCoordinates (AtCompression q a ha imm).ker) : Primitives :=
  let e := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let K := (e.symm ((cubicKernelCoordinatesEquiv _).symm l))
  P.primitive b p.2 (supportedRankKernelCoordinates (P.compression P.center) (K,(P.rawRead p).1 K))

theorem MaterialKernelPatch.gaussianLeftPrimitive_original
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource) (l : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    P.gaussianLeftPrimitive b q a ha imm p l =
      originalStressCoordinates b (P.material_source p.2 (P.within_support _ hp))
        (P.gaussianLeftTensor b q a ha imm p.1 p.2 hp l) := by
  let hs := P.within_support (materialRawDecode p.1,p.2) hp
  let s := (p.2,(P.rawRead p).2)
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e₀ := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let i := supportedRankKernelCoordinates (P.compression P.center)
  let K := e₀.symm (enc.symm l)
  let w := i (K,(P.rawRead p).1 K)
  change P.primitive b p.2 w=_
  rw [P.primitive_original b p.2 hs]
  apply congrArg (originalStressCoordinates b (P.material_source p.2 hs))
  change (P.heldCoord p.2 hs w).val=
    (P.heldCoord p.2 hs ((P.formEquiv b s hs).symm (P.formEquiv b s hs w))).val
  rw [LinearEquiv.symm_apply_apply]

theorem MaterialKernelPatch.gaussianLeftPrimitive_smoothAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (p : Z → Parameter×ChartSpace)
    (l : Z → CubicKernelCoordinates (AtCompression q a ha imm).ker) (y : Z) (hy : p y ∈P.rawSource)
    (sp : ContDiffAt ℝ ∞ p y) (sl : ContDiffAt ℝ ∞ l y) :
    ContDiffAt ℝ ∞ (fun t => P.gaussianLeftPrimitive b q a ha imm (p t) (l t)) y := by
  let e₀ := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let c := (enc.symm.trans e₀.symm).toContinuousLinearEquiv
  let K : Z → (P.compression P.center).ker := fun t => c (l t)
  have sk : ContDiffAt ℝ ∞ K y := c.contDiffAt.comp y sl
  have sr := (P.raw_submersion.2.1.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y sp
  have frame := (P.primitive_smooth b).contDiffAt (P.open_support.mem_nhds (P.within_support _ hy))
  exact (frame.comp y sp.snd).clm_apply ((supportedRankKernelCoordinates (P.compression P.center)).contDiffAt.comp y
    (sk.prodMk (sr.fst.clm_apply sk)))

/-- A single integer master mode evaluated with its material angular speed. -/
def MaterialKernelPatch.gaussianModeSpeed (x : ChartSpace) (A T : Primitives) (η : Cov) (r : Fin (n/20) → ℤ) : ℝ :=
  let φ := P.gaussianScalarFirst (Slow r) x
  -(integerRowCharacter r (μ x).2).sin * materialPencilRead b T φ φ * materialPencilRead b A φ η

def MaterialKernelPatch.gaussianSpeedPacket (p : Parameter×ChartSpace) (A T : Primitives) (η : Cov) : Obs :=
  let x := p.2
  let mode := P.gaussianModeSpeed b x A T η
  (fun i => -(δ*siteAmplitude Target d i (μ x).1.1)*∑ l,C.mulVec (Detector i) l *
    (mode (Master (recv i) l 0)+mode (Master (recv i) l 1)+mode (Master (recv i) l 0+Master (recv i) l 1)),
   ∑ j : Label,(P.mask x j * materialPencilRead b T (P.beta x j) (P.beta x j) *
     materialPencilRead b A (P.beta x j) η) • P.gaussianReadInAmbient p j 1)

/-- The declared vector is actually in the original normal fiber in
the second slot, including both closed pulse faces. -/
theorem MaterialKernelPatch.gaussianSpeedPacket_normal (p : Parameter×ChartSpace) (A T : Primitives) (η : Cov) :
    (P.gaussianSpeedPacket b p A T η).2∈Nrm (μ p.2).1.1 := by
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (materialPairRead z (f := f) ord radius B (μ p.2) p.1 j 1).property

theorem MaterialKernelPatch.gaussianSpeedPacket_smoothAt
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : Z → Parameter×ChartSpace) (A T : Z → Primitives) (η : Z → Cov)
    (y : Z) (hy : p y∈P.rawSource) (sp : ContDiffAt ℝ ∞ p y)
    (sA : ContDiffAt ℝ ∞ A y) (sT : ContDiffAt ℝ ∞ T y) (sη : ContDiffAt ℝ ∞ η y) :
    ContDiffAt ℝ ∞ (fun t => P.gaussianSpeedPacket b (p t) (A t) (T t) (η t)) y := by
  let base := P.open_support.mem_nhds (P.within_support (materialRawDecode (p y).1,(p y).2) hy)
  let joint := P.raw_submersion.1.mem_nhds hy
  have formA := (materialPencilRead b).contDiffAt.comp y sA
  have formT := (materialPencilRead b).contDiffAt.comp y sT
  have chars (r : Fin (n/20) → ℤ) := ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial (Fin (n/20)) ∞).1 r).2.2
  have mode (r : Fin (n/20) → ℤ) :
      ContDiffAt ℝ ∞ (fun t => P.gaussianModeSpeed b (p t).2 (A t) (T t) (η t) r) y := by
    have sc := (materialCharacterFunctional r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
    have hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by simpa only [materialCharacterFunctional_apply] using sc
    have φ := ((P.gaussianScalarFirst_smooth _ hφ).contDiffAt base).comp y sp.snd
    have sin := (((chars r).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn P.mark_smooth)).contDiffOn.contDiffAt base).comp y sp.snd
    exact (sin.neg.mul ((formT.clm_apply φ).clm_apply φ)).mul ((formA.clm_apply φ).clm_apply sη)
  obtain ⟨_,beta,mask⟩ := P.measured_rows_smooth b hf hflag hsite
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have amp := (((siteAmplitude_contMDiff Target d hinner i).comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth))).contDiffOn.contDiffAt base).comp y sp.snd
    exact (contDiffAt_const.mul amp).neg.mul (ContDiffAt.sum fun l _ =>
      contDiffAt_const.mul (((mode _).add (mode _)).add (mode _)))
  · apply ContDiffAt.sum
    intro j _
    have β := ((beta j).contDiffAt base).comp y sp.snd
    have msk := ((mask j).contDiffAt base).comp y sp.snd
    exact ((msk.mul ((formT.clm_apply β).clm_apply β)).mul ((formA.clm_apply β).clm_apply sη)).smul
      (((P.gaussianReadInAmbient_smooth spray j 1).contDiffAt joint).comp y sp)

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
