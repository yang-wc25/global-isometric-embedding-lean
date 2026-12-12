import CriticalEmbedding.Coefficients.NativeGaussianSpeedContraction
import CriticalEmbedding.Coefficients.NativeOriginalStressFrame

/-! Invariance of the complete normal read and the transported stress under
changes of the velocity coordinate at a fixed value. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "ℓ" => sprayLabel n
local notation "UnitMark" => ((M × Icc (0:ℝ) 1) × Torus (n/20))

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

private abbrev normalPair (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : UnitMark) (p : Parameter) (i : Label) (j : Fin 2) : Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto
    (materialSpray (f := f) radius B (materialRawDecode (n := n) p) (spraySlow ord v.1) i
      (sprayTwoReads z v i j))

private theorem normal_column_sum {I J W : Type*} [Fintype I]
    [AddCommGroup W] [Module ℝ W] (names : J ≃ I) (weight : I → ℝ)
    (u v : I → W) (same : ∀ j, u (names j) = v (names j)) :
    (∑ l, weight l • u l) = ∑ l, weight l • v l := by
  apply Finset.sum_congr rfl
  intro l _
  obtain ⟨j,rfl⟩ := names.surjective l
  rw [same]

private theorem normal_residual_eq (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : UnitMark) (p q : Parameter)
    (eq : ∀ i,normalPair z (f := f) ord radius B v p i 0=normalPair z (f := f) ord radius B v q i 0) :
    let col := gaussianValueColumn (f := f) ord radius B v
    originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col p l).toLinearMap) v.2=
      originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col q l).toLinearMap) v.2 := by
  intro col
  apply LinearMap.ext
  intro Q
  rw [originalFourierResidual_apply,originalFourierResidual_apply]
  refine normal_column_sum (ℓ)
    (fun l => installedOptionalMask «D» sf ds l v.1.1 *
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 l) Q)
    (terminalFourierVector z (fun l => (col p l).toLinearMap) v.2)
    (terminalFourierVector z (fun l => (col q l).toLinearMap) v.2) ?_
  intro j
  simp only [col,terminalFourierVector,gaussianValueColumn,sprayTwoReads,Equiv.symm_apply_apply]
  exact eq j

section ValuePacket
variable {ord : lo≤hi} (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (v : ((M × Icc (0:ℝ) 1) × Torus (n/20))) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f v.1.1)

/-- The full finite operator in the chosen original normal output
basis. Its argument includes precisely the zeroth sphere readings. -/
def gaussianValuePacket (p : Parameter) : Old v.1.1 →L[ℝ] (Fin h → ℝ) :=
  let col := gaussianValueColumn (f := f) ord radius B v p
  (packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap
    (originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2)).toContinuousLinearMap

local notation "VP" => gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code
  (ord := ord) radius B v names basis

theorem gaussianValuePacket_fixed (p q : Parameter)
    (same : ∀ i,normalPair z (f := f) ord radius B v p i 0=normalPair z (f := f) ord radius B v q i 0) :
    VP p=VP q := by
  have eq := normal_residual_eq «D» raw z sf ds ord radius B v p q same
  exact congrArg (fun R : Old v.1.1 →ₗ[ℝ] Nrm v.1.1 =>
    (packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap R).toContinuousLinearMap) eq

end ValuePacket

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

set_option maxHeartbeats 1100000 in
private theorem MaterialKernelPatch.normalSlope (p q : Parameter) (a : ChartSpace)
    (hp : (p,a)∈P.rawSource) (hq : (q,a)∈P.rawSource)
    (same : ∀ i,normalPair z (f := f) ord radius B (μ a) p i 0 = normalPair z (f := f) ord radius B (μ a) q i 0) :
    (P.rawRead (p,a)).1 = (P.rawRead (q,a)).1 := by
  let v := μ a
  let k := sprayMark ord v
  let mc := fun t => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    radius B (materialRawDecode (n := n) t) k
  let col := gaussianValueColumn (f := f) ord radius B v
  let R := fun t => originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col t l).toLinearMap) v.2
  have restrict (t : Parameter) : (R t).domRestrict (Hold k).ker = (mc t).toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [mc,materialCompression,SmallEndpoint.weak,SmallEndpoint.operator_coordinates] <;> rfl
  have eq : R p = R q := normal_residual_eq «D» raw z sf ds ord radius B v p q same
  have ck : (mc p).toLinearMap = (mc q).toLinearMap := by
    rw [←restrict,←restrict,eq]
  let dp := (materialRawDecode (n := n) p,a)
  let dq := (materialRawDecode (n := n) q,a)
  let J := P.heldCoord a (P.within_support dp hp)
  let F (t : Raw × ChartSpace) :=
    supportedKernelParametrization (P.compression P.center) P.center_onto (P.compression t)
  have im : (F dp).range.map J.toLinearMap = (F dq).range.map J.toLinearMap :=
    (P.kernel_eq dp hp).trans ((congrArg LinearMap.ker ck).trans (P.kernel_eq dq hq).symm)
  apply ContinuousLinearMap.ext
  intro x
  have hx : J (F dp x) ∈ (F dq).range.map J.toLinearMap := by
    rw [← im]
    exact ⟨F dp x, ⟨x, rfl⟩, rfl⟩
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx
  have pair : (y, (P.rawRead (q,a)).1 y) = (x, (P.rawRead (p,a)).1 x) :=
    (supportedRankKernelCoordinates (P.compression P.center)).injective (J.injective hy)
  have fst : y = x := congrArg Prod.fst pair
  subst y
  exact (congrArg Prod.snd pair).symm

/-- At an actual mark each right polar reading has canonical normal
coordinates. The Gram inverse uses the complete measured and weak
operator at that same parameter. -/
def MaterialKernelPatch.gaussianNormalRead (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov) : Fin h → ℝ :=
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p
  NativeNormalCoefficients.coefficients R (packetPolarRow (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap

theorem MaterialKernelPatch.gaussianNormalRead_fixed
    (p q : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (hq : (q,x)∈P.rawSource)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov)
    (same : ∀ i,normalPair z (f := f) ord radius B (μ x) p i 0 =
      normalPair z (f := f) ord radius B (μ x) q i 0) :
    P.gaussianNormalRead p x hp names basis u v=P.gaussianNormalRead q x hq names basis u v := by
  let hs := P.within_support (materialRawDecode (n := n) p,x) hp
  let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
  exact congrArg (fun R : Old (μ x).1.1 →L[ℝ] (Fin h → ℝ) =>
    NativeNormalCoefficients.coefficients R (packetPolarRow (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap)
    (gaussianValuePacket_fixed «D» raw z m ρ sf θ d ds ε δ C code radius B (μ x) names basis p q same)

set_option maxHeartbeats 1400000 in
/-- The transported left coordinate gives the same original tensor,
even if the two velocity readings differ. -/
theorem MaterialKernelPatch.gaussianTensor_fixed (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p p' : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (hp' : (p',x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (same : ∀ i,normalPair z (f := f) ord radius B (μ x) p i 0 =
      normalPair z (f := f) ord radius B (μ x) p' i 0)
    (Q : (AtCompression q a ha imm).ker) :
    let K := (P.graphFrameEquiv b q a ha imm).symm Q
    let tensor := fun (t : Parameter) (ht : (t,x)∈P.rawSource) =>
      let hs := P.within_support (materialRawDecode (n := n) t,x) ht
      let E' := P.formEquiv b (MarkAt t x) hs
      (P.heldCoord x hs (E'.symm (P.graphFrameEquiv b t x ht imm K).val)).val
    tensor p hp = tensor p' hp' := by
  intro K tensor
  let split := supportedRankKernelCoordinates (P.compression P.center)
  let hs := P.within_support (materialRawDecode (n := n) p,x) hp
  let J := fun d₀ : P.domain => (P.heldCoord x hs d₀).val
  let F := fun t : Parameter => split (K,(P.rawRead (t,x)).1 K)
  have cancel (t : Parameter) (ht : (t,x)∈P.rawSource) :
      tensor t ht = J (F t) := by
    let E' := P.formEquiv b (MarkAt t x)
      (P.within_support (materialRawDecode (n := n) t,x) ht)
    exact congrArg J (E'.symm_apply_apply (F t))
  have slope := P.normalSlope p p' x hp hp' same
  have key : F p = F p' :=
    congrArg (fun y : ((P.compression P.center).ker)ᗮ => split (K,y))
      (DFunLike.congr_fun slope K)
  exact (cancel p hp).trans ((congrArg J key).trans (cancel p' hp').symm)

set_option maxHeartbeats 1000000 in
theorem MaterialKernelPatch.gaussianValuePacket_onto (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p x hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) :
    Surjective (gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p) := by
  let v := μ x
  let s := MarkAt p x
  let hs := P.within_support (materialRawDecode (n := n) p,x) hp
  let k := sprayMark ord v
  let G₀ := (Hold k).toLinearMap
  let col := gaussianValueColumn (f := f) ord radius B v p
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun l => (col l).toLinearMap) v.2
  let mc := MC radius B (materialRawDecode (n := n) p) k
  have restrict : R.domRestrict G₀.ker = mc.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [mc,materialCompression,SmallEndpoint.weak,SmallEndpoint.operator_coordinates] <;> rfl
  have hit : Surjective (R.domRestrict G₀.ker) := by
    intro y
    obtain ⟨Q,hQ⟩ := onto (P.normalCoord s imm y)
    refine ⟨P.heldCoord x hs ((P.formEquiv b s hs).symm Q),?_⟩
    rw [restrict]
    exact (P.normalCoord s imm).injective hQ
  exact packetStratumRows_onto names basis G₀ R gonto hit

/-- Agreement with every appointed solution of the full transpose
equations applies to the existing, possibly transported, physical
normal frame as well. -/
theorem MaterialKernelPatch.gaussianNormalRead_unique (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (p : Parameter) (x : ChartSpace) (hp : (p,x)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p x hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ x))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1) (u v : Cov) (e : Fin h → ℝ) :
    let hs := P.within_support (materialRawDecode (n := n) p,x) hp
    let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source x hs)).choose.toContinuousLinearMap
    let R := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names basis p
    (∀ Q,∑ j,e j*R Q j=packetPolarRow (μ x).1.1 (cot u) (cot v) Q) →
      P.gaussianNormalRead p x hp names basis u v=e := by
  intro hs cot R eq
  exact NativeNormalCoefficients.coefficients_unique R
    (P.gaussianValuePacket_onto b width spray p x hp imm onto gonto names basis)
    (packetPolarRow (μ x).1.1 (cot u) (cot v)).toContinuousLinearMap e eq

end MaterialPatchProofs

#print axioms gaussianValuePacket_fixed
#print axioms MaterialKernelPatch.gaussianNormalRead_fixed
#print axioms MaterialKernelPatch.gaussianTensor_fixed
#print axioms MaterialKernelPatch.gaussianValuePacket_onto
#print axioms MaterialKernelPatch.gaussianNormalRead_unique

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
