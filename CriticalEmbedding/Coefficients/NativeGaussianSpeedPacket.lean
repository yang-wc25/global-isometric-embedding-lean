import CriticalEmbedding.Coefficients.NativeGaussianJointPacket
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates

/-! The angular derivative of the original held and weak output on the polarized material tangent. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance speedFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite speedFiberNorm

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name

local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation "Paid" => (Fin («D».beforePulse+1) → ℝ)
local notation "Obs" => (Paid × Amb)
private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation:max "Slow" r:arg => (fun x => dotProduct (fun j => ((r j : ℤ) : ℝ)) (masterSlowMap axis raw x))
local notation "Master" => sprayMasterRow z
local notation "Target" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))

/-- Read the fixed component of a kernel graph in the center splitting. -/
private def MaterialKernelPatch.gaussianLeftKernelMap
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    CubicKernelCoordinates (AtCompression q a ha imm).ker →L[ℝ] (P.compression P.center).ker :=
  let C₀ := AtCompression q a ha imm
  let enc := cubicKernelCoordinatesEquiv C₀.ker
  let hs := P.within_support (materialRawDecode (n := n) q,a) ha
  let read := P.formEquiv b (MarkAt q a) hs
  let split := supportedRankKernelCoordinates (P.compression P.center)
  let back := read.symm.toLinearMap.comp (C₀.ker.subtype.comp enc.symm.toLinearMap)
  let unshear := split.symm.toLinearEquiv.toLinearMap.comp back
  let fixed : CubicKernelCoordinates C₀.ker →ₗ[ℝ] (P.compression P.center).ker :=
    (LinearMap.fst ℝ _ _).comp unshear
  fixed.toContinuousLinearMap

/-- Evaluate the same graph coordinate at the current mark in the physical fiber. -/
def MaterialKernelPatch.gaussianLeftTensor
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) : Old (μ x).1.1 :=
  let K := P.gaussianLeftKernelMap b q a ha imm v
  let w := supportedRankKernelCoordinates (P.compression P.center) (K,(P.rawRead (p,x)).1 K)
  (P.heldCoord x (P.within_support (materialRawDecode (n := n) p,x) hx) w).val

/-- The full original left tensor in unordered primitive coordinates.
Both its moving graph and the signed frame slot are allowed to vary. -/
def MaterialKernelPatch.gaussianLeftPrimitive
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter×ChartSpace) (l : CubicKernelCoordinates (AtCompression q a ha imm).ker) : Primitives :=
  let K := P.gaussianLeftKernelMap b q a ha imm l
  P.primitive b p.2 (supportedRankKernelCoordinates (P.compression P.center) (K,(P.rawRead p).1 K))

theorem MaterialKernelPatch.gaussianLeftPrimitive_original
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource) (l : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    P.gaussianLeftPrimitive b q a ha imm p l =
      originalStressCoordinates b (P.material_source p.2 (P.within_support (materialRawDecode (n := n) p.1,p.2) hp))
        (P.gaussianLeftTensor b q a ha imm p.1 p.2 hp l) := by
  let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
  let K := P.gaussianLeftKernelMap b q a ha imm l
  exact P.primitive_original b p.2 hs (supportedRankKernelCoordinates (P.compression P.center) (K,(P.rawRead p).1 K))

theorem MaterialKernelPatch.gaussianLeftPrimitive_smoothAt
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (p : Z → Parameter×ChartSpace)
    (l : Z → CubicKernelCoordinates (AtCompression q a ha imm).ker) (y : Z) (hy : p y ∈P.rawSource)
    (sp : ContDiffAt ℝ ∞ p y) (sl : ContDiffAt ℝ ∞ l y) :
    ContDiffAt ℝ ∞ (fun t => P.gaussianLeftPrimitive b q a ha imm (p t) (l t)) y := by
  let extract := P.gaussianLeftKernelMap b q a ha imm
  let K : Z → (P.compression P.center).ker := fun t => extract (l t)
  have sk : ContDiffAt ℝ ∞ K y := extract.contDiff.contDiffAt.comp y sl
  have sr := (P.raw_submersion.2.1.contDiffAt (P.raw_submersion.1.mem_nhds hy)).comp y sp
  have hs := P.within_support (materialRawDecode (n := n) (p y).1,(p y).2) hy
  have frame := (P.primitive_smooth b).contDiffAt (P.open_support.mem_nhds hs)
  let split := supportedRankKernelCoordinates (P.compression P.center)
  have sw := split.toContinuousLinearMap.contDiff.contDiffAt.comp y (sk.prodMk (sr.fst.clm_apply sk))
  exact (frame.comp y sp.snd).clm_apply sw

/-- A single integer master mode evaluated with its material angular speed. -/
def MaterialKernelPatch.gaussianModeSpeed (x : ChartSpace) (A T : Primitives) (η : Cov) (r : Fin (n/20) → ℤ) : ℝ :=
  let φ := P.gaussianScalarFirst (Slow r) x
  (-(integerRowCharacter r (μ x).2).sin) * materialPencilRead b T φ φ * materialPencilRead b A φ η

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
  dsimp only [MaterialKernelPatch.gaussianSpeedPacket]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  let v := μ p.2
  let w := materialSpray (f := f) radius B (materialRawDecode (n := n) p.1) (spraySlow ord v.1) j
    (sprayTwoReads z v j 1)
  exact ((Nrm v.1.1).orthogonalProjectionOnto w).property

section SpeedForm
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

private theorem speedFormEval {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (read : X →L[ℝ] Y →L[ℝ] Y →L[ℝ] ℝ) (y : Z)
    ⦃A : Z → X⦄ ⦃u v : Z → Y⦄ (sa : ContDiffAt ℝ ∞ A y)
    (su : ContDiffAt ℝ ∞ u y) (sv : ContDiffAt ℝ ∞ v y) :
    ContDiffAt ℝ ∞ (fun t => read (A t) (u t) (v t)) y := by
  letI : NormedAddCommGroup (Y →L[ℝ] Y →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Y) (F := Y →L[ℝ] ℝ)
  letI : NormedSpace ℝ (Y →L[ℝ] Y →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := Y) (F := Y →L[ℝ] ℝ)
  have sr : ContDiffAt ℝ ∞ (fun t => read (A t)) y := read.contDiff.contDiffAt.comp y sa
  exact (sr.clm_apply su).clm_apply sv

end SpeedForm

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem MaterialKernelPatch.gaussianSpeedPacket_smoothAt
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : Z → Parameter×ChartSpace) (A T : Z → Primitives) (η : Z → Cov)
    (y : Z) (hy : p y∈P.rawSource) (sp : ContDiffAt ℝ ∞ p y)
    (sA : ContDiffAt ℝ ∞ A y) (sT : ContDiffAt ℝ ∞ T y) (sη : ContDiffAt ℝ ∞ η y) :
    ContDiffAt ℝ ∞ (fun t => P.gaussianSpeedPacket b (p t) (A t) (T t) (η t)) y := by
  let base := P.open_support.mem_nhds (P.within_support (materialRawDecode (n := n) (p y).1,(p y).2) hy)
  let joint := P.raw_submersion.1.mem_nhds hy
  have smoothRead := speedFormEval (X := Primitives) (Y := Cov) (materialPencilRead b) y
  have chars (r : Fin (n/20) → ℤ) := ((NewBatch05.contMDiff_integerRowCharacter_and_torusPolynomial (Fin (n/20)) ∞).1 r).2.2
  have mode (r : Fin (n/20) → ℤ) :
      ContDiffAt ℝ ∞ (fun t => P.gaussianModeSpeed b (p t).2 (A t) (T t) (η t) r) y := by
    have sc := (materialCharacterFunctional (n := n) r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
    have hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by simpa only [Function.comp_def,materialCharacterFunctional_apply (n := n)] using sc
    have φ := ((P.gaussianScalarFirst_smooth _ hφ).contDiffAt base).comp y sp.snd
    have sin := (((chars r).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn P.mark_smooth)).contDiffOn.contDiffAt base).comp y sp.snd
    exact (sin.neg.mul (smoothRead sT φ φ)).mul (smoothRead sA φ sη)
  obtain ⟨_,beta,mask⟩ := P.measured_rows_smooth b hf hflag hsite
  dsimp only [MaterialKernelPatch.gaussianSpeedPacket]
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    have amp := (((siteAmplitude_contMDiff Target d hinner i).comp_contMDiffOn
      (contMDiff_fst.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn P.mark_smooth))).contDiffOn.contDiffAt base).comp y sp.snd
    exact (contDiffAt_const.mul amp).neg.mul (ContDiffAt.sum fun l _ =>
      contDiffAt_const.mul
        (((mode (Master (recv i) l 0)).add (mode (Master (recv i) l 1))).add
          (mode (Master (recv i) l 0 + Master (recv i) l 1))))
  · apply ContDiffAt.sum
    intro j _
    have β := ((beta j).contDiffAt base).comp y sp.snd
    have msk := ((mask j).contDiffAt base).comp y sp.snd
    exact ((msk.mul (smoothRead sT β β)).mul (smoothRead sA β sη)).smul
      (((P.gaussianReadInAmbient_smooth spray j 1).contDiffAt joint).comp y sp)

local notation "ℓ" => sprayLabel n

private theorem gaussian_speed_reorder (a b c d : ℝ) : a*b*c*d=a*c*d*b := by ring

set_option maxHeartbeats 900000 in
/-- One mode can be evaluated on any tangent that represents this polar row. -/
theorem MaterialKernelPatch.gaussianModeSpeed_of_read
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (x : ChartSpace) (hx : x∈P.support)
    (A T : Primitives) (η : Cov)
    (tangent : TangentSpace IM (μ x).1.1)
    (read : ∀ ξ : Cov, materialPencilRead b A ξ η =
      (ξ.comp (chart_tangent_equiv (P.material_source x hx)).choose.toContinuousLinearMap) tangent) (r : Fin (n/20) → ℤ) :
    let y := (μ x).1.1
    let co := originalStressCoordinates b (P.material_source x hx)
    P.gaussianModeSpeed b x A T η r=
      physicalModeCovector «D» raw y (co.symm T) (μ x).2 r tangent := by
  intro y co
  have sc := (materialCharacterFunctional (n := n) r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
  have hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by simpa only [Function.comp_def,materialCharacterFunctional_apply (n := n)] using sc
  have dir := read (P.gaussianScalarFirst (Slow r) x)
  rw [P.gaussianScalarFirst_pull (Slow r) hφ x hx] at dir
  simp only [MaterialKernelPatch.gaussianModeSpeed,P.gaussianScalarSquare b _ hφ x hx,
    dir,physicalModeCovector,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,co,y] <;> rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Evaluate both components of the original packet before choosing the normal lift. -/
theorem MaterialKernelPatch.gaussianSpeedPacket_contract_of_read
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (p : Parameter×ChartSpace) (hx : p.2∈P.support) (A T : Primitives) (η : Cov)
    (tangent : TangentSpace IM (μ p.2).1.1)
    (read : ∀ ξ : Cov, materialPencilRead b A ξ η =
      (ξ.comp (chart_tangent_equiv (P.material_source p.2 hx)).choose.toContinuousLinearMap) tangent)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (e : Fin h → ℝ) :
    let v := μ p.2
    let co := originalStressCoordinates b (P.material_source p.2 hx)
    let col (l : OldLine n) := (Nrm v.1.1).orthogonalProjectionOnto.comp
      (materialSpray (f := f) radius B (materialRawDecode (n := n) p.1) (spraySlow ord v.1) ((ℓ).symm l))
    let val := P.gaussianSpeedPacket b p A T η
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 (co.symm T) v.2
      col names basis e tangent =
      paidNormalCovector names e val.1 +
        weakNormalCovector names basis e ⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ := by
  intro v co col val
  let frame := (chart_tangent_equiv (P.material_source p.2 hx)).choose
  let β := P.beta p.2
  let coeff (j : Label) := P.mask p.2 j * materialPencilRead b T (β j) (β j) * materialPencilRead b A (β j) η
  let speed (j : Label) := (Nrm v.1.1).orthogonalProjectionOnto
    (materialSpray (f := f) radius B (materialRawDecode (n := n) p.1) (spraySlow ord v.1) j
      (sprayTwoReads z v j 1))
  let W := weakNormalCovector names basis e
  have velocity (j : Label) : fastFourierColumn z col v.2 (ℓ j) = speed j := by
    simp only [col,fastFourierColumn,speed,sprayTwoReads,Equiv.symm_apply_apply] <;> rfl
  have paid : physicalHeldCovectors «D» raw z d δ C code v.1.1 (co.symm T) v.2 tangent=val.1 := by
    funext i
    simp only [physicalHeldCovectors,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
      LinearMap.add_apply,smul_eq_mul,val,MaterialKernelPatch.gaussianSpeedPacket,
      P.gaussianModeSpeed_of_read b hf p.2 hx A T η tangent read,co,v] <;> rfl
  have lifted : (⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ : Nrm v.1.1)=∑ j,coeff j • speed j := by
    apply Subtype.ext
    change (∑ j,coeff j • (speed j).val)=(∑ j,coeff j • speed j).val
    exact (map_sum (Nrm v.1.1).subtypeL (fun j : Label => coeff j • speed j) Finset.univ).symm
  have cov (j : Label) : (β j).comp frame.toContinuousLinearMap=terminalCovector «D» raw z v.1.1 (ℓ j) :=
    materialCovectorInChart_pullback «D» raw z P.anchor v.1.1 (P.material_source p.2 hx) hf j
  have square (j : Label) : materialPencilRead b T (β j) (β j)=
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 (ℓ j)) (co.symm T) := by
    rw [P.gaussianPrimitivePolar b p.2 hx T,cov]
    exact HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M v.1.1)
      (co.symm T) (terminalCovector «D» raw z v.1.1 (ℓ j))
  have displacement (j : Label) : materialPencilRead b A (β j) η=terminalCovector «D» raw z v.1.1 (ℓ j) tangent := by
    rw [read (β j),cov j]
  rw [lifted,map_sum]
  simp only [physicalFastCovector,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul]
  change (paidNormalCovector names e (physicalHeldCovectors «D» raw z d δ C code v.1.1 (co.symm T) v.2 tangent))+
    (∑ j : OldLine n,(installedOptionalMask «D» sf ds j v.1.1 * W (fastFourierColumn z col v.2 j) *
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 j) (co.symm T)) *
      terminalCovector «D» raw z v.1.1 j tangent) =_
  rw [paid]
  congr 1
  rw [←(ℓ).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeff,velocity,map_smul,smul_eq_mul,square,displacement]
  exact gaussian_speed_reorder (installedOptionalMask «D» sf ds (ℓ j) v.1.1) (W (speed j))
    (originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 (ℓ j)) (co.symm T))
    (terminalCovector «D» raw z v.1.1 (ℓ j) tangent)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianModeSpeed_of_read
#print axioms MaterialKernelPatch.gaussianSpeedPacket_contract_of_read

#print axioms MaterialKernelPatch.gaussianLeftPrimitive_original
#print axioms MaterialKernelPatch.gaussianLeftPrimitive_smoothAt
#print axioms MaterialKernelPatch.gaussianSpeedPacket_normal
#print axioms MaterialKernelPatch.gaussianSpeedPacket_smoothAt

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
