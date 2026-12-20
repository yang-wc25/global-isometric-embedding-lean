import CriticalEmbedding.Coefficients.NativeOriginalOrdinarySpectrum
import CriticalEmbedding.Coefficients.NativeOriginalQuadraticHost

/-! At one attained mark the opening curve meets the angular neighborhood
with the prescribed spectral ratio. The compact analytic quadratic chart
is centered at that same ordinary point. -/

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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

private local instance (priority := 2500) physicalCotangentNorm (x : M) :
    NormedAddCommGroup (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ))
private local instance (priority := 2500) physicalCotangentSpace (x : M) :
    NormedSpace ℝ (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))
private local instance (priority := 2500) physicalCotangentFinite (x : M) :
    FiniteDimensional ℝ (TangentSpace IM x →L[ℝ] ℝ) :=
  inferInstanceAs (FiniteDimensional ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))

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

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "AngularTime" => (ℝ×ℝ)
local notation "TwoRows" => (Fin 2 → ℝ)

open CriticalEmbedding.NewBatch06
open scoped Matrix.Norms.Elementwise

/-- Keep the selected root, Hessian and time when strengthening its
pointwise geometric interpretation. -/
theorem OriginalOpeningSpectrum.map {P V : AngularTime → TwoRows →ₗ[ℝ] Matrix ι (Fin 2) ℝ}
    {b : Fin 2 → TwoRows} {g h : AngularTime → Prop} {α : ℝ}
    (bought : OriginalOpeningSpectrum P V b g α) (keep : ∀ z,g z → h z) :
    OriginalOpeningSpectrum P V b h α := by
  obtain ⟨p,t,c,q,root,H,pp,pa,tp,ta,atHit,tail⟩ := bought
  exact ⟨p,t,c,q,root,H,pp,pa,tp,ta,keep (p,t) atHit,tail⟩

end Spectrum

section MaterialPatchProofs
set_option backward.isDefEq.respectTransparency true
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.gaussianLeftTensor
  MaterialKernelPatch.gaussianNormalRead MaterialKernelPatch.movingGaussianMatrices
  MaterialKernelPatch.openedReadTables originalOpeningRiesz cubicKernelCoordinatesEquiv
  physicalFastCovector OriginalOpeningReserve openingReadTable
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

attribute [local irreducible] phaseRowGram physicalReadingForms columnsOfRealImag GoodGaussianPair

section Program

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}

local notation:max "Y_at" w:arg h:arg => CubicKernelCoordinates (Module.Dual ℝ (C_at w h).ker)
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)
local notation:max "AtStress" w:arg hx:arg => P.varyingStressEquiv b q a ha (w).1.1 (w).1.2 hx imm
local notation:max "Native" w:arg hx:arg => P.nativeStressAtMark b (w).1.1 (w).1.2 hx imm
local notation:max "RieszAt" w:arg hx:arg => originalOpeningRiesz (W_at w) (C_at w hx)
local notation:max "Cot" w:arg hx:arg => P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) (w).1.1,(w).1.2) hx)

local notation:max "TrueCov" w:arg => (TangentSpace IM (μ (w).1.2).1.1 →L[ℝ] ℝ)

/-- The flag-plane chart of the opening embeds in the full affine
projective chart by retaining the same covector increment. -/
private def includeOrdinaryAngle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : Submodule ℝ X) (piv : CubicWitnessPivot X ℝ) : (A⊓piv.read.ker) →L[ℝ] piv.read.ker :=
  (Submodule.inclusion (show A⊓piv.read.ker≤piv.read.ker from inf_le_right)).toContinuousLinearMap

/-- The whole ambient menu is bought before either quadratic. The
irrational spectral click has a chart through its very own angular
coordinate. Physical determinants may use two independently chosen
open subsets of the same ordinary sheet. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryQuadraticSpectrumAt
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let native := Native w hx
  let τ' := native ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧ finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      (∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0) ∧
      L.ordinarySpectrumWhere w hx j names normal basis (fun v g =>
        let x := includeOrdinaryAngle plane pivot v
        (x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) ∧ g)

/-- The entire ordinary interval and every oscillator divisor use the
same covector, left injection and genuine projective chart. -/
def MaterialKernelPatch.RawSignedProgram.ordinaryQuadraticReserveAt
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ w.1.2).1.1)) : Prop :=
  let u := L.u j w
  let cot := (Cot w hx).toContinuousLinearEquiv
  let W' := W_at w
  let C' := C_at w hx
  let k := k₀ w
  let native := Native w hx
  let τ' := native ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))
  let ordinary := {x : pivot.read.ker | finrank ℝ (rightAt W' C' (u+(x:Cov)))=2}
  ∃ (gauge : pivot.read u=1) (U : Set pivot.read.ker),
    let chart := (originalAngularChart pivot u gauge).trans cot
    let ang (x : pivot.read.ker) := chart (1,x)
    IsOpen U ∧ 0∈U ∧ (0:pivot.read.ker)∈closure (U∩ordinary) ∧ finrank ℝ (TrueCov w)=n ∧
      (∀ x∈U,0<sign*originalSquare (I := IM) k.1 (ang x) τ'.val) ∧
      (∀ O : Set pivot.read.ker,IsOpen O → (O∩(U∩ordinary)).Nonempty →
        ∀ Q : QuadraticForm ℝ (TrueCov w),Q≠0 → ∃ x∈O∩(U∩ordinary),Q (ang x)≠0) ∧
      (∀ O O' : Set pivot.read.ker,IsOpen O → IsOpen O' →
        (O∩(U∩ordinary)).Nonempty → (O'∩(U∩ordinary)).Nonempty →
        ∀ B : QuadraticMap ℝ (TrueCov w) (QuadraticForm ℝ (TrueCov w)),B≠0 →
          ∃ x∈O∩(U∩ordinary),∃ x'∈O'∩(U∩ordinary),B (ang x) (ang x')≠0) ∧
      L.ordinaryReserveWhere w hx j names normal basis (fun v g =>
        let x := includeOrdinaryAngle plane pivot v
        (x∈U∩ordinary ∧ OriginalOrdinaryJetAt 96 chart ordinary U x) ∧ g)

theorem MaterialKernelPatch.RawSignedProgram.ordinary_quadratic_reserve_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : GoodGaussianPair (L.gaussianMatrices b P names normal basis w j)) :
    L.ordinaryQuadraticReserveAt w hx j names (normal w.1.2) (basis w.1.2) := by
  classical
  obtain ⟨gauge,U,openU,origin,acc,dim,signs,hosts,single,mixed⟩ := L.original_host_of_schur w hw hx j schur
  have atZero : (0:Tang) ∈ includeOrdinaryAngle plane pivot ⁻¹' U := by
    change includeOrdinaryAngle plane pivot 0 ∈ U
    rw [map_zero]
    exact origin
  have small : includeOrdinaryAngle plane pivot ⁻¹' U ∈ 𝓝 (0:Tang) :=
    (openU.preimage (includeOrdinaryAngle plane pivot).continuous).mem_nhds atZero
  obtain ⟨ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,bought⟩ :=
    L.ordinary_reserve_inside w hw hx j hf names normal basis schur
      (includeOrdinaryAngle plane pivot ⁻¹' U) small good
  have signs' : ∀ x∈U,0<sign*originalSquare (I := IM) (k₀ w).1
      (((originalAngularChart pivot (L.u j w) gauge).trans (Cot w hx).toContinuousLinearEquiv) (1,x))
      ((Native w hx) ((AtStress w hx) ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))).val := by
    intro x hxU
    rw [P.ordinary_native_stress_eq_intrinsic b w.1 hx imm]
    exact signs x hxU
  refine ⟨gauge,U,openU,origin,acc,dim,signs',single,mixed,ψ,r,l,d₂,hd₂,center,a₀,c₀,c₁,radius',gain,ind,pr,pg,low,rows,?_⟩
  intro α hα
  apply (bought α hα).map
  intro y inside
  obtain ⟨sub,physical⟩ := inside
  have onSheet : includeOrdinaryAngle plane pivot (ψ y) ∈ U := sub
  have rank : finrank ℝ ((rightAt (W_at w) (C_at w hx) (L.u j w + (ψ y : Cov))).map (Cot w hx).toLinearMap) = 2 :=
    physical.2.2.2.1
  have ord : includeOrdinaryAngle plane pivot (ψ y) ∈
      {x : pivot.read.ker | finrank ℝ (rightAt (W_at w) (C_at w hx) (L.u j w + (x : Cov))) = 2} :=
    ((rightAt (W_at w) (C_at w hx) (L.u j w + (ψ y : Cov))).equivMapOfInjective
      (Cot w hx).toLinearMap (Cot w hx).injective).finrank_eq.trans rank
  exact ⟨⟨⟨onSheet,ord⟩,(hosts (includeOrdinaryAngle plane pivot (ψ y)) ⟨onSheet,ord⟩).2.2⟩,physical⟩

theorem MaterialKernelPatch.RawSignedProgram.ordinary_quadratic_spectrum_of_winning_group
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F) (w : Z) (hw : w∈L.region) (hx : w.1∈P.rawSource)
    (j : G) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (schur : Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w)))
    (good : GoodGaussianPair (L.gaussianMatrices b P names normal basis w j)) :
    L.ordinaryQuadraticSpectrumAt w hx j names (normal w.1.2) (basis w.1.2) := by
  obtain ⟨gauge,U,opened,origin,closure,dim,signs,single,mixed,branch⟩ :=
    L.ordinary_quadratic_reserve_of_winning_group w hw hx j hf names normal basis schur good
  exact ⟨gauge,U,opened,origin,closure,dim,signs,single,mixed,
    L.reserve_to_spectrum w hx j names (normal w.1.2) (basis w.1.2) _ branch⟩

end Program
end MaterialPatchProofs

section PhysicalMarks

open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
set_option backward.isDefEq.respectTransparency true
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.cotangentReindex intrinsicTerminalSchur
  MaterialKernelPatch.RawSignedProgram.gaussianMatrices
  phaseRowGram physicalReadingForms columnsOfRealImag

variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f x)} {base : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {sign : ℝ}
local notation "At" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "Pick" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "OpAt" P:arg p:arg a:arg ha:arg => (P).cubicCompression b p (Pick P p a)
  ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
private local instance ordinaryMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

/-- Select a positive spectral opening in the unrestricted projective
host of the same winning physical group and the same original stress. -/
theorem OriginalGaussianUnitAt.ordinary_quadratic_spectrum (y : At)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : OrdinaryPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.ordinaryQuadraticSpectrumAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (n := n) (M := M) (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  let normal := fun (x : ChartSpace) => originalGaussianBasis (n := n) (M := M) (f := f) imm (μ x).1.1
  let coords := fun (x : ChartSpace) => originalGaussianTangent b (μ x).1.1
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,j,mem,hit,
    L.ordinary_quadratic_spectrum_of_winning_group (w.1.val,w.2) mem w.1.property j hf Names normal coords schur ⟨rank,ind⟩⟩

theorem OriginalGaussianUnitAt.ordinary_quadratic_reserve (y : At)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (success : OriginalGaussianUnitAt b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm base sign y) :
    ∃ (μ : ChartSpace → UnitMark) (P : OrdinaryPatch ord radius B μ) (a : ChartSpace) (ha : (base,a)∈P.rawSource),
      let s := Pick P base a
      let cmp := OpAt P base a ha
      ∃ (onto : Surjective cmp) (τ : cmp.ker) (plane : Submodule ℝ Cov) (piv : Fin (finrank ℝ Cov)),
        finrank ℝ plane=n/9 ∧
        ∃ (F : RegularSignedGroupFamily (materialCubicHeld (P.cubicOperator b s)) cmp onto τ sign plane
            (Submodule.span ℝ (Set.range (P.cubicBeta s))) (originalMaterialPivot (X := Cov) piv) (P.cubicBeta s) (P.cubicMask s) n)
          (L : P.RawSignedProgram b base a ha imm F) (w : P.rawSource × CubicKernelCoordinates cmp.ker) (j : Fin (n/(17*96))),
          (w.1.val,w.2)∈L.region ∧ P.movingStressMarkMap b base a ha imm w=y ∧
          L.ordinaryQuadraticReserveAt (w.1.val,w.2) w.1.property j Names
            (originalGaussianBasis (n := n) (M := M) (f := f) imm (μ w.1.val.2).1.1) (originalGaussianTangent b (μ w.1.val.2).1.1) := by
  obtain ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,mem,hit,j,schur,_,rank,ind,_⟩ := success
  let normal := fun (x : ChartSpace) => originalGaussianBasis (n := n) (M := M) (f := f) imm (μ x).1.1
  let coords := fun (x : ChartSpace) => originalGaussianTangent b (μ x).1.1
  exact ⟨μ,P,a,ha,onto,τ,plane,piv,dim,F,L,w,j,mem,hit,
    L.ordinary_quadratic_reserve_of_winning_group (w.1.val,w.2) mem w.1.property j hf Names normal coords schur ⟨rank,ind⟩⟩

end PhysicalMarks

#print axioms OriginalOpeningSpectrum.map
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_quadratic_spectrum_of_winning_group
#print axioms MaterialKernelPatch.RawSignedProgram.ordinary_quadratic_reserve_of_winning_group
#print axioms OriginalGaussianUnitAt.ordinary_quadratic_spectrum
#print axioms OriginalGaussianUnitAt.ordinary_quadratic_reserve

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
