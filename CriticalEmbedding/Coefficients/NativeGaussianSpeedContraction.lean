import CriticalEmbedding.Coefficients.NativeGaussianSpeedPacket
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates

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

/-- The stratum computation and the complete frame have the same three kinds of rows. -/
private theorem speedPacketRows {h m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin r)) (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    completePacketOperator names basis Γ R = packetStratumRows names basis Γ R := by
  apply LinearMap.ext
  intro v
  funext j
  obtain ⟨a,rfl⟩ := names.symm.surjective j
  rcases a with i | (u | i) <;> simp [completePacketOperator, packetStratumRows]

private theorem gaussian_speed_reorder (a b c d : ℝ) : a*b*c*d=a*c*d*b := by ring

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

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation:max "Slow" r:arg => (fun x => dotProduct (fun j => ((r j : ℤ) : ℝ)) (masterSlowMap axis raw x))

theorem MaterialKernelPatch.gaussianModeSpeed_spec
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (x : ChartSpace) (hx : x∈P.support)
    (A T : Primitives) (η : Cov) (r : Fin (n/20) → ℤ) :
    let y := (μ x).1.1
    let co := originalStressCoordinates b (P.material_source x hx)
    let e := (chart_tangent_equiv (P.material_source x hx)).choose
    let tangent := originalStressTangent y (co.symm A) (η.comp e.toContinuousLinearMap)
    P.gaussianModeSpeed b x A T η r=
      physicalModeCovector «D» raw y (co.symm T) (μ x).2 r tangent := by
  intro y co e tangent
  have sc := (materialCharacterFunctional (n := n) r).contDiff.contMDiff.comp (masterSlowMap_smooth axis raw hf)
  have hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by simpa only [Function.comp_def,materialCharacterFunctional_apply (n := n)] using sc
  have dir := P.gaussianPrimitivePolar b x hx A (P.gaussianScalarFirst (Slow r) x) η
  rw [P.gaussianScalarFirst_pull (Slow r) hφ x hx] at dir
  change materialPencilRead b A (P.gaussianScalarFirst (Slow r) x) η=
    originalPolarRow y (mvfderiv IM (Slow r) y) (η.comp e.toContinuousLinearMap) (co.symm A) at dir
  rw [←originalStressTangent_read] at dir
  simp only [MaterialKernelPatch.gaussianModeSpeed,P.gaussianScalarSquare b _ hφ x hx,dir,physicalModeCovector,
    LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,tangent,co,y,e]

theorem MaterialKernelPatch.gaussianSpeedPacket_contract
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (p : Parameter×ChartSpace) (hx : p.2∈P.support) (A T : Primitives) (η : Cov)
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ p.2).1.1) (e : Fin h → ℝ) :
    let v := μ p.2
    let co := originalStressCoordinates b (P.material_source p.2 hx)
    let frame := (chart_tangent_equiv (P.material_source p.2 hx)).choose
    let tangent := originalStressTangent v.1.1 (co.symm A) (η.comp frame.toContinuousLinearMap)
    let val := P.gaussianSpeedPacket b p A T η
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 (co.symm T) v.2
      (materialMarkColumn (f := f) ord radius B v p.1) names basis e tangent =
      paidNormalCovector names e val.1 +
        weakNormalCovector names basis e ⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ := by
  intro v co frame tangent val
  let β := P.beta p.2
  let coeff (j : Label) := P.mask p.2 j * materialPencilRead b T (β j) (β j) * materialPencilRead b A (β j) η
  let speed (j : Label) := materialPairRead z (f := f) ord radius B v p.1 j 1
  let W := weakNormalCovector names basis e
  let col := materialMarkColumn (f := f) ord radius B v p.1
  have paid : physicalHeldCovectors «D» raw z d δ C code v.1.1 (co.symm T) v.2 tangent=val.1 := by
    funext i
    simp only [physicalHeldCovectors,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.sum_apply,
      LinearMap.add_apply,smul_eq_mul,val,MaterialKernelPatch.gaussianSpeedPacket]
    apply congrArg (_ * ·)
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (_ * ·)
    simp only [P.gaussianModeSpeed_spec b hf p.2 hx A T η]
  have lifted : (⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ : Nrm v.1.1)=∑ j,coeff j • speed j := by
    apply Subtype.ext
    change (∑ j,coeff j • (speed j).val)=(∑ j,coeff j • speed j).val
    exact ((Nrm v.1.1).subtypeL.map_sum (fun j => coeff j • speed j) Finset.univ).symm
  have cov (j : Label) : (β j).comp frame.toContinuousLinearMap=terminalCovector «D» raw z v.1.1 (ℓ j) :=
    materialCovectorInChart_pullback «D» raw z P.anchor v.1.1 (P.material_source p.2 hx) hf j
  have square (j : Label) : materialPencilRead b T (β j) (β j)=
      originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 (ℓ j)) (co.symm T) := by
    rw [P.gaussianPrimitivePolar b p.2 hx T,cov]
    exact HeldPencil.bilinear_diagonal (Stress.referenceNormalSprayStressQuadratic IM M v.1.1)
      (co.symm T) (terminalCovector «D» raw z v.1.1 (ℓ j))
  have displacement (j : Label) : materialPencilRead b A (β j) η=terminalCovector «D» raw z v.1.1 (ℓ j) tangent := by
    rw [P.gaussianPrimitivePolar b p.2 hx A,cov]
    exact (originalStressTangent_read v.1.1 (co.symm A) (η.comp frame.toContinuousLinearMap)
      (terminalCovector «D» raw z v.1.1 (ℓ j))).symm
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
  simp only [coeff,speed,materialMarkColumn_velocity,col,map_smul,smul_eq_mul,square,displacement]
  exact gaussian_speed_reorder (installedOptionalMask «D» sf ds (ℓ j) v.1.1) (W (speed j))
    (originalSquare (I := IM) v.1.1 (terminalCovector «D» raw z v.1.1 (ℓ j)) (co.symm T))
    (terminalCovector «D» raw z v.1.1 (ℓ j) tangent)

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
    let cot := P.cotangentReindex (MarkAt p.1 p.2) hs
    let tangent := originalStressTangent v.1.1 (co.symm A) (cot η)
    let e := P.gaussianNormalRead p.1 p.2 hp names basis u w
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 (co.symm T) v.2
      (materialMarkColumn (f := f) ord radius B v p.1) names basis e tangent =
      materialPencilRead b Q u w := by
  intro v hs co cot tangent e
  let s := MarkAt p.1 p.2
  let k := sprayMark ord v
  let val := P.gaussianSpeedPacket b p A T η
  let col := materialMarkColumn (f := f) ord radius B v p.1
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun j => (col j).toLinearMap) v.2
  obtain ⟨e',⟨rep,_⟩,_⟩ := P.signed_weak_vector b width p.1 s hs imm onto gonto spray names basis u ⟨w,right⟩
  have exact' (S : Old v.1.1) : ∑ i,e' i*packetStratumRows names basis (Hold k).toLinearMap R S i=
      originalPolarRow v.1.1 (cot u) (cot w) S := by
    simpa only [R,col,speedPacketRows,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using rep S
  have eEq : e=e' := P.gaussianNormalRead_unique b width spray p.1 p.2 hp imm onto gonto names basis u w e' exact'
  have pay : Hold k (co.symm Q)=val.1 := by
    unfold MaterialKernelPatch.gaussianJointPacket at eq
    rw [dif_pos hs] at eq
    have proj := congrArg Prod.fst eq
    exact proj
  have normal : R (co.symm Q)=⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ := by
    apply Subtype.ext
    unfold MaterialKernelPatch.gaussianJointPacket at eq
    rw [dif_pos hs] at eq
    have proj := congrArg Prod.snd eq
    exact proj
  rw [P.gaussianSpeedPacket_contract b hf p hs A T η names basis e,←pay,←normal,
    ←completeNormalCoefficient_split names basis (Hold k).toLinearMap R e (co.symm Q),eEq,exact']
  exact (P.gaussianPrimitivePolar b p.2 hs Q u w).symm

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianModeSpeed_spec
#print axioms MaterialKernelPatch.gaussianSpeedPacket_contract
#print axioms MaterialKernelPatch.gaussianSpeedPacket_lift_reads

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
