import CriticalEmbedding.Coefficients.NativeGaussianCompactPrices
import CriticalEmbedding.Coefficients.NativeGaussianParameterJets
import CriticalEmbedding.Coefficients.NativeGaussianPriceFloors
import CriticalEmbedding.Coefficients.NativeGaussianCoreJets
import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
import CriticalEmbedding.Coefficients.NativeOriginalGroupNorms
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-! Finite-order prices for the actual Gaussian products and structured target on the same moving signed-group cores. Arbitrary appointed tangent and normal frames are not assumed smooth. -/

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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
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

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))}
variable {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
variable {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
variable {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
variable (prog : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (sign:=sign)
    (plane:=plane) (pivot:=pivot) F)
variable {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "k₀" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm

variable {b P}

attribute [local irreducible] MaterialKernelPatch.varyingStressEquiv
  MaterialKernelPatch.nativeStressAtMark MaterialKernelPatch.physicalWeakReading
  MaterialKernelPatch.RawSignedProgram.floorAt

/-- Select the physical floor and one entire derivative budget independently,
before the order to be used in the installation is supplied. -/
private theorem fix_gaussian_floor {Low : ℝ → Prop} {High : ℕ → ℝ → Prop}
    (lower : ∃ κ : ℝ, 0 < κ ∧ Low κ)
    (upper : ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧ ∀ k, High k (price k)) :
    ∃ κ : ℝ, 0 < κ ∧ Low κ ∧
      ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧ ∀ k, High k (price k) := by
  obtain ⟨κ,hκ,low⟩ := lower
  exact ⟨κ,hκ,low,upper⟩

private theorem fixed_gaussian_order {Low : ℝ → Prop} {High : ℕ → ℝ → Prop} (order : ℕ)
    (paid : ∃ κ : ℝ, 0 < κ ∧ Low κ ∧
      ∃ price : ℕ → ℝ, Monotone price ∧ (∀ k, 0 < price k) ∧ ∀ k, High k (price k)) :
    ∃ κ price : ℝ, 0 < κ ∧ 0 < price ∧ High order price ∧ Low κ := by
  obtain ⟨κ,hκ,low,price,_,hp,high⟩ := paid
  exact ⟨κ,price order,hκ,hp order,high order,low⟩

/-- These are the four numerical bounds, the original stress energy and
the full physical weak reading at a common positive threshold on K. -/
def MaterialKernelPatch.RawSignedProgram.originalGaussianFloor (K : Set Z) (κ : ℝ) : Prop :=
  ∀ w∈K,∃ hx : w.1∈P.rawSource,
    let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
    let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
    let frame := fun i : Gamma×Fin 96 =>
      (nat (e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (prog.left i.1 w i.2)))).val
    let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
    prog.floorAt w hx κ ∧
      (∀ t : Gamma×Fin 96 → ℝ,‖t‖=1 →
        κ≤stressMetricForm g (k₀ w).1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
      ∃ (onto' : Surjective (C_at w hx))
        (right : ∀ j i,prog.right j w i∈rightAt (W_at w) (C_at w hx) (prog.u j w)),
        let weak := fun i : Gamma×Fin 2 => P.physicalWeakReading b w.1.1 (mark₀ w) hs imm onto'
          (prog.u i.1 w) ⟨_,right i.1 i.2⟩
        ∀ t : Gamma×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖

/-- The physical floor is fixed before any normal or tangent coordinate
frame, derivative order or Gaussian price sequence is supplied. Keep the
same marked compression as the original norm theorem. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_floor
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ : ℝ,0<κ ∧ prog.originalGaussianFloor (g:=g) K κ := by
  exact prog.compact_original_group_norms (g:=g) width spray hf hflag hsite hinner hsol K compact within

/-- The same physical floor works for every later appointment of normal
and tangent coordinates. Only the derivative price sequence is selected
after those coordinates, and every order uses that one sequence. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds_before_frames
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ : ℝ,0<κ ∧ prog.originalGaussianFloor (g:=g) K κ ∧
      ∀ (h₀ r₀ : ℕ) (names₀ : Fin h₀ ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r₀))
        (basis₀ : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) →
          CriticalEmbedding.E r₀ ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
        (coords₀ : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) →
          Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1)),
        ∃ price : ℕ → ℝ,Monotone price ∧ (∀ k,0<price k) ∧
          ∀ k,prog.gaussianJetBounds names₀ basis₀ coords₀ k K (price k) := by
  obtain ⟨κ,hκ,low⟩ := prog.compact_original_gaussian_floor
    (g:=g) width spray hf hflag hsite hinner hsol K compact within
  refine ⟨κ,hκ,low,?_⟩
  intro h₀ r₀ names₀ basis₀ coords₀
  exact prog.compact_gaussian_jet_prices names₀ basis₀ coords₀ width spray hf hflag hsite hinner
    hsol gonto K compact within

/-- Fix the original stress and weak floor before the derivative order.
Every price is for this same signed program, compact core and metric. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds_all_orders
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ>0,prog.originalGaussianFloor (g:=g) K κ ∧
      ∃ price : ℕ → ℝ,Monotone price ∧ (∀ k,0<price k) ∧
        ∀ k,prog.gaussianJetBounds names basis coords k K (price k) := by
  obtain ⟨κ,hκ,low,prices⟩ := prog.compact_original_gaussian_bounds_before_frames
    (g:=g) width spray hf hflag hsite hinner hsol gonto K compact within
  exact ⟨κ,hκ,low,prices h r names basis coords⟩

/-- The complete physical price book keeps the prescribed-metric stress
norm, the original normal-dual norm, all four numerical floors, and the
full Gaussian derivative bounds on exactly the same continued program. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k : PaidMark n M lo hi,Surjective (Hold k))
    (order : ℕ) (K : Set Z) (compact : IsCompact K) (within : K⊆prog.region) :
    ∃ κ price : ℝ,0<κ ∧ 0<price ∧ prog.gaussianJetBounds names basis coords order K price ∧
      ∀ w∈K,∃ hx : w.1∈P.rawSource,
        let e := P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm
        let nat := P.nativeStressAtMark b w.1.1 w.1.2 hx imm
        let frame := fun i : Gamma×Fin 96 =>
          (nat (e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (prog.left i.1 w i.2)))).val
        let hs := P.within_support (materialRawDecode (n := n) w.1.1,w.1.2) hx
        let k := sprayMark ord (μ w.1.2)
        let s := MarkAt w.1.1 w.1.2
        let W := Forms b P s
        let C' := AtCompression w.1.1 w.1.2 hx imm
        prog.floorAt w hx κ ∧
          (∀ t : Gamma×Fin 96 → ℝ,‖t‖=1 →
            κ≤stressMetricForm g k.1 (∑ i,t i • frame i) (∑ i,t i • frame i)) ∧
          ∃ (onto' : Surjective C') (right : ∀ j i,prog.right j w i∈rightAt W C' (prog.u j w)),
            let weak := fun i : Gamma×Fin 2 => P.physicalWeakReading b w.1.1 s hs imm onto'
              (prog.u i.1 w) ⟨_,right i.1 i.2⟩
            ∀ t : Gamma×Fin 2 → ℝ,‖t‖=1 → κ≤‖(∑ i,t i • weak i).toContinuousLinearMap‖ := by
  change ∃ κ price : ℝ,0<κ ∧ 0<price ∧
    prog.gaussianJetBounds names basis coords order K price ∧ prog.originalGaussianFloor (g:=g) K κ
  have paid := prog.compact_original_gaussian_bounds_all_orders
    (g:=g) names basis coords width spray hf hflag hsite hinner hsol gonto K compact within
  exact fixed_gaussian_order (Low:=prog.originalGaussianFloor (g:=g) K)
    (High:=fun k => prog.gaussianJetBounds names basis coords k K) order paid

#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_floor
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds_before_frames
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds_all_orders
#print axioms MaterialKernelPatch.RawSignedProgram.compact_original_gaussian_bounds

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
