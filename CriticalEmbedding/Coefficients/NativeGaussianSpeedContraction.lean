import CriticalEmbedding.Coefficients.NativeGaussianSpeedPacket

/-! Contract the actual angular variation with the unique complete-packet polar coefficient. -/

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
  have sc := (materialCharacterFunctional r).contDiff.contMDiff.comp (masterSlowMap axis raw hf)
  have hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (Slow r) := by simpa only [materialCharacterFunctional_apply] using sc
  have dir := P.gaussianPrimitivePolar b x hx A (P.gaussianScalarFirst (Slow r) x) η
  rw [P.gaussianScalarFirst_pull _ hφ] at dir
  change materialPencilRead b A (P.gaussianScalarFirst (Slow r) x) η=originalPolarRow y _ _ (co.symm A) at dir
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
    simp only [P.gaussianPrimitivePolar b p.2 hx T,cov,originalPolarRow_diagonal]
  have displacement (j : Label) : materialPencilRead b A (β j) η=terminalCovector «D» raw z v.1.1 (ℓ j) tangent := by
    simp only [P.gaussianPrimitivePolar b p.2 hx A,cov,originalStressTangent_read,tangent]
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
  change _=installedOptionalMask «D» sf ds (ℓ j) v.1.1 * _ * _ * _
  ring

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
    let hs := P.within_support (materialRawDecode p.1,p.2) hp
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
    simpa only [R,col,materialMarkColumn_elected «D» raw z m ρ sf θ d ds ε δ C code width radius B spray] using rep S
  have eEq : e=e' := P.gaussianNormalRead_unique b width spray p.1 p.2 hp imm onto gonto names basis u w e' exact'
  have pay : Hold k (co.symm Q)=val.1 := by
    unfold MaterialKernelPatch.gaussianJointPacket at eq
    rw [dif_pos hs] at eq
    exact congrArg Prod.fst eq
  have normal : R (co.symm Q)=⟨val.2,P.gaussianSpeedPacket_normal b p A T η⟩ := by
    apply Subtype.ext
    unfold MaterialKernelPatch.gaussianJointPacket at eq
    rw [dif_pos hs] at eq
    exact congrArg Prod.snd eq
  rw [P.gaussianSpeedPacket_contract b hf p hs A T η names basis e,←pay,←normal,
    ←completeNormalCoefficient_split names basis (Hold k).toLinearMap R e (co.symm Q),eEq,exact']
  exact (P.gaussianPrimitivePolar b p.2 hs Q u w).symm

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
