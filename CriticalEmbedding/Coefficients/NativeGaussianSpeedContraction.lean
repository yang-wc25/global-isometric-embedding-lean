import CriticalEmbedding.Coefficients.NativeGaussianSpeedPacket

/-! Contract the actual angular variation with the unique complete-packet polar coefficient. -/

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

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

/- The following are the projected Fourier column and the tangent given by
   the double dual. Neither one requires a choice of a signed group. -/
abbrev gaussianValueColumn (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
    (v : (M × Icc (0:ℝ) 1) × Torus (n/20)) (q : Parameter) (l : OldLine n) :
    FourEnergy →L[ℝ] Nrm v.1.1 :=
  (Nrm v.1.1).orthogonalProjectionOnto.comp
    (materialSpray (f := f) radius B (materialRawDecode (n := n) q) (spraySlow ord v.1) ((ℓ).symm l))

abbrev gaussianPolarTangent (x : M) (Q : Old x) (η : TangentSpace IM x →L[ℝ] ℝ) : TangentSpace IM x :=
  let read := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp
    (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ)).toLinearMap
  (Module.evalEquiv ℝ (TangentSpace IM x)).symm read

private theorem gaussianPolarTangent_read (x : M) (Q : Old x) (η ξ : TangentSpace IM x →L[ℝ] ℝ) :
    ξ (gaussianPolarTangent x Q η) = packetPolarRow x ξ η Q := by
  let A := (LinearMap.toContinuousLinearMap : Module.Dual ℝ (TangentSpace IM x) ≃ₗ[ℝ] (TangentSpace IM x →L[ℝ] ℝ))
  let L := ((HeldPencil.bilinear (Stress.referenceNormalSprayStressQuadratic IM M x) Q).flip η).comp A.toLinearMap
  exact DFunLike.congr_fun ((Module.evalEquiv ℝ (TangentSpace IM x)).apply_symm_apply L) ξ.toLinearMap

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

theorem MaterialKernelPatch.gaussianModeSpeed_spec
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (x : ChartSpace) (hx : x∈P.support)
    (A T : Primitives) (η : Cov) (r : Fin (n/20) → ℤ) :
    let y := (μ x).1.1
    let co := originalStressCoordinates b (P.material_source x hx)
    let e := (chart_tangent_equiv (P.material_source x hx)).choose
    let tangent := gaussianPolarTangent y (co.symm A) (η.comp e.toContinuousLinearMap)
    P.gaussianModeSpeed b x A T η r=
      physicalModeCovector «D» raw y (co.symm T) (μ x).2 r tangent := by
  intro y co e tangent
  refine P.gaussianModeSpeed_of_read b hf x hx A T η tangent ?_ r
  intro ξ
  rw [P.gaussianPrimitivePolar b x hx A]
  exact (gaussianPolarTangent_read y (co.symm A)
    (η.comp e.toContinuousLinearMap) (ξ.comp e.toContinuousLinearMap)).symm

theorem MaterialKernelPatch.gaussianSpeedPacket_contract
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (p : Parameter×ChartSpace) (hx : p.2∈P.support) (A T : Primitives) (η : Cov)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (e : Fin h → ℝ) :
    let v := μ p.2
    let co := originalStressCoordinates b (P.material_source p.2 hx)
    let frame := (chart_tangent_equiv (P.material_source p.2 hx)).choose
    let tangent := gaussianPolarTangent v.1.1 (co.symm A) (η.comp frame.toContinuousLinearMap)
    let val := P.gaussianSpeedPacket b p A T η
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 (co.symm T) v.2
      (gaussianValueColumn (f := f) ord radius B v p.1) names basis e tangent =
      paidNormalCovector names e val.1 +
        weakNormalCovector names basis e ⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ := by
  intro v co frame tangent val
  refine P.gaussianSpeedPacket_contract_of_read b hf p hx A T η tangent ?_ names basis e
  intro ξ
  rw [P.gaussianPrimitivePolar b p.2 hx A]
  exact (gaussianPolarTangent_read v.1.1 (co.symm A)
    (η.comp frame.toContinuousLinearMap) (ξ.comp frame.toContinuousLinearMap)).symm

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The signed right direction solves the full polar equation.  Hence
any input with the indicated physical angular output gives the same
scalar Gaussian entry. -/
theorem MaterialKernelPatch.gaussianSpeedPacket_lift_reads
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (p : Parameter×ChartSpace) (hp : p∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression p.1 p.2 hp imm)) (gonto : Surjective (Hold (sprayMark ord (μ p.2))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (u w η : Cov)
    (right : w ∈ rightAt (materialCubicHeld (P.cubicOperator b (MarkAt p.1 p.2)))
      (AtCompression p.1 p.2 hp imm) u) (A T Q : Primitives)
    (eq : P.gaussianJointPacket b p Q=P.gaussianSpeedPacket b p A T η) :
    let v := μ p.2
    let hs := P.within_support (materialRawDecode (n := n) p.1,p.2) hp
    let co := originalStressCoordinates b (P.material_source p.2 hs)
    let cot := fun ξ : Cov => ξ.comp (chart_tangent_equiv (P.material_source p.2 hs)).choose.toContinuousLinearMap
    let tangent := gaussianPolarTangent v.1.1 (co.symm A) (cot η)
    let e := NativeNormalCoefficients.coefficients
      (packetStratumRows names basis (Hold (sprayMark ord v)).toLinearMap
        (originalFourierResidual «D» raw z sf ds v.1.1
          (fun l => (gaussianValueColumn (f := f) ord radius B v p.1 l).toLinearMap) v.2)).toContinuousLinearMap
      (packetPolarRow v.1.1 (cot u) (cot w)).toContinuousLinearMap
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 (co.symm T) v.2
      (gaussianValueColumn (f := f) ord radius B v p.1) names basis e tangent =
      materialPencilRead b Q u w := by
  intro v hs co cot tangent e
  let s := MarkAt p.1 p.2
  let k := sprayMark ord v
  let val := P.gaussianSpeedPacket b p A T η
  let col := gaussianValueColumn (f := f) ord radius B v p.1
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun j => (col j).toLinearMap) v.2
  let G := (Hold k).toLinearMap
  let mc := materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B
    (materialRawDecode (n := n) p.1) k
  have restrict : R.domRestrict G.ker = mc.toLinearMap := by
    apply LinearMap.ext
    intro y
    simp only [mc,materialCompression,SmallEndpoint.weak,SmallEndpoint.operator_coordinates] <;> rfl
  have hit : Surjective (R.domRestrict G.ker) := by
    intro y
    obtain ⟨z',hz'⟩ := onto (P.normalCoord s imm y)
    refine ⟨P.heldCoord p.2 hs ((P.formEquiv b s hs).symm z'),?_⟩
    rw [restrict]
    exact (P.normalCoord s imm).injective hz'
  let F := packetStratumRows names basis G R
  have ontoF : Surjective F := packetStratumRows_onto names basis G R gonto hit
  let pol := packetPolarRow v.1.1 (cot u) (cot w)
  have kill (t : F.ker) : pol t.val = 0 := by
    have both : t.val ∈ G.ker ⊓ R.ker :=
      (packetStratumRows_ker names basis G R).le t.property
    let T₀ : G.ker := ⟨t.val,both.1⟩
    obtain ⟨d₀,hd⟩ := (P.heldCoord p.2 hs).surjective T₀
    have mz : mc T₀ = 0 :=
      (DFunLike.congr_fun restrict T₀).symm.trans (show R t.val = 0 from both.2)
    let E' := P.formEquiv b s hs
    let C₁ := AtCompression p.1 p.2 hp imm
    let W := materialCubicHeld (P.cubicOperator b s)
    have hk : E' d₀ ∈ C₁.ker := by
      change P.normalCoord s imm (mc (P.heldCoord p.2 hs (E'.symm (E' d₀)))) = 0
      rw [E'.symm_apply_apply,hd,mz,map_zero]
    have van : P.materialForm b s d₀ u w = 0 :=
      DFunLike.congr_fun (show pencilAt W C₁ u w = 0 from right) (⟨E' d₀,hk⟩ : C₁.ker)
    have ident : P.materialForm b s d₀ u w = pol (P.heldCoord p.2 hs d₀).val :=
      P.materialForm_original b s hs d₀ u w
    rw [hd] at ident
    exact ident.symm.trans van
  obtain ⟨e',exact',_⟩ := (packetNormalCoefficient_iff F ontoF pol).mpr kill
  have eEq : e=e' :=
    NativeNormalCoefficients.coefficients_unique F.toContinuousLinearMap ontoF pol.toContinuousLinearMap e' exact'
  have out : (Hold k (co.symm Q), (R (co.symm Q)).val) = val := by
    unfold MaterialKernelPatch.gaussianJointPacket at eq
    rw [dif_pos hs] at eq
    exact eq
  have pay : Hold k (co.symm Q) = val.1 := congrArg Prod.fst out
  have normal : R (co.symm Q) =
      (⟨val.2, P.gaussianSpeedPacket_normal b p A T η⟩ : Nrm v.1.1) := by
    apply Subtype.ext
    exact congrArg Prod.snd out
  have decomp := completeNormalCoefficient_split names basis G R e' (co.symm Q)
  have polar := decomp.symm.trans (exact' (co.symm Q))
  change paidNormalCovector names e' (Hold k (co.symm Q)) +
      weakNormalCovector names basis e' (R (co.symm Q)) = pol (co.symm Q) at polar
  rw [← eEq, pay, normal] at polar
  exact (P.gaussianSpeedPacket_contract b hf p hs A T η names basis e).trans
    (polar.trans (P.gaussianPrimitivePolar b p.2 hs Q u w).symm)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianModeSpeed_spec
#print axioms MaterialKernelPatch.gaussianSpeedPacket_contract
#print axioms MaterialKernelPatch.gaussianSpeedPacket_lift_reads

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
