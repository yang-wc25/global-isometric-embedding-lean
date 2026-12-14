import CriticalEmbedding.Coefficients.NativeGaussianCoreJets
import CriticalEmbedding.Coefficients.NativeGaussianGroupRegularity
import CriticalEmbedding.Coefficients.NativeMovingSignedFloors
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
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 3500000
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

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
  (prog : P.RawSignedProgram b q a ha imm F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "Pair" w:arg hx:arg j:arg => P.movingGaussianMatrices b q a ha imm names basis coords (w).1.1 (w).1.2 hx
  (prog.u j w) (prog.right j w) (prog.left j w)

variable {b P}
local notation "Entry" => Gamma × Fin 2 × Fin 2 × Fin 96 × Fin 96

private theorem compactProductAndTargetPullbacks
    {I X Y F G : Type*} [Finite I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (order : ℕ) (products : I → Y → F) (target : Y → G)
    (ψ : X → Y) (K V : Set X) (U : Set Y) (compact : IsCompact K) (opened : IsOpen V)
    (within : K ⊆ V) (smooth : ContDiffOn ℝ ∞ ψ V) (maps : MapsTo ψ V U)
    (entries : ∀ i, ContDiffOn ℝ ∞ (products i) U) (structured : ContDiffOn ℝ ∞ target U) :
    ∃ price : ℝ, 0 < price ∧
      (∀ i k, k ≤ order → ∀ x ∈ K, ‖iteratedFDeriv ℝ k (products i ∘ ψ) x‖ ≤ price) ∧
      ∀ k, k ≤ order → ∀ x ∈ K, ‖iteratedFDeriv ℝ k (target ∘ ψ) x‖ ≤ price := by
  obtain ⟨p,pp,hp⟩ := Continuation.compactChartPullbackFiniteOrders order products
    (fun _ => ψ) (fun _ => K) (fun _ => V) (fun _ => U)
    (fun _ => compact) (fun _ => opened) (fun _ => within) (fun _ => smooth.of_le (by simp))
    (fun _ => maps) (fun i => (entries i).of_le (by simp))
  obtain ⟨t,_,ht⟩ := Continuation.compactChartPullbackFiniteOrders (I := Unit) order (fun _ => target)
    (fun _ => ψ) (fun _ => K) (fun _ => V) (fun _ => U)
    (fun _ => compact) (fun _ => opened) (fun _ => within) (fun _ => smooth.of_le (by simp))
    (fun _ => maps) (fun _ => structured.of_le (by simp))
  exact ⟨max p t, pp.trans_le (le_max_left _ _),
    fun i k hk x hx => (hp i k hk x hx).trans (le_max_left _ _),
    fun k hk x hx => (ht () k hk x hx).trans (le_max_right _ _)⟩

/-- Reparameterizing a real program before pricing gives bounds for the
actual pullbacks. This applies to the chart and pulse changes in a later
installation without replacing the Gaussian product by a chosen frame. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_jets
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (order : ℕ) (ψ : X→Z) (K V : Set X) (compact : IsCompact K) (opened : IsOpen V) (within : K⊆V)
    (smooth : ContDiffOn ℝ ∞ ψ V) (maps : MapsTo ψ V prog.region) :
    ∃ price : ℝ,0<price ∧
      (∀ i k,k≤order → ∀ x∈K,
        ‖iteratedFDeriv ℝ k (prog.gaussianProduct names basis coords i ∘ ψ) x‖≤price) ∧
      (∀ k,k≤order → ∀ x∈K,‖iteratedFDeriv ℝ k
        (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left ∘ ψ) x‖≤price) := by
  exact compactProductAndTargetPullbacks order (prog.gaussianProduct names basis coords)
    (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left)
    ψ K V prog.region compact opened within smooth maps
    (prog.gaussianProduct_smooth names basis coords width spray hf hflag hsite hinner hsol gonto)
    (prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto)

local notation "Spatial" => (ChartSpace × CubicKernelCoordinates (AtCompression q a ha imm).ker)

/-- Fixed-parameter derivatives are genuine derivatives in the marked
material and stress variables. Joint smoothness is used to obtain one
constant for every parameter in the original compact parameter family. -/
theorem MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_jets
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol) (gonto : ∀ k,Surjective (Hold k))
    (order : ℕ) (A : Set Parameter) (K : Set Spatial) (compactA : IsCompact A) (compactK : IsCompact K)
    (within : ∀ p∈A,∀ x∈K,((p,x.1),x.2)∈prog.region) :
    ∃ price : ℝ,0<price ∧
      (∀ i k,k≤order → ∀ p∈A,∀ x∈K,
        ‖iteratedFDeriv ℝ k (fun y : Spatial => prog.gaussianProduct names basis coords i ((p,y.1),y.2)) x‖≤price) ∧
      (∀ k,k≤order → ∀ p∈A,∀ x∈K,‖iteratedFDeriv ℝ k
        (fun y : Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
          prog.u prog.right prog.left ((p,y.1),y.2)) x‖≤price) := by
  let repack (v : Parameter×Spatial) : Z := ((v.1,v.2.1),v.2.2)
  let U : Set (Parameter×Spatial) := repack ⁻¹' prog.region
  have sr : ContDiff ℝ ∞ repack := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
  have opened : IsOpen U := prog.opened.preimage sr.continuous
  have contained : A×ˢK⊆U := fun v hv => within v.1 hv.1 v.2 hv.2
  have entrySmooth (i : Entry) : ContDiffOn ℝ order
      (fun v : Parameter×Spatial => prog.gaussianProduct names basis coords i (repack v)) U :=
    ((prog.gaussianProduct_smooth names basis coords width spray hf hflag hsite hinner hsol gonto i).comp
      sr.contDiffOn (fun _ h => h)).of_le (by simp)
  have targetSmooth : ContDiffOn ℝ order
      (fun v : Parameter×Spatial => P.continuedGaussianTarget b q a ha imm names basis coords
        prog.u prog.right prog.left (repack v)) U :=
    ((prog.structured_smooth b P names basis coords width spray hf hflag hsite hinner hsol gonto).comp
      sr.contDiffOn (fun _ h => h)).of_le (by simp)
  have first := Continuation.compactSmoothParameterFiniteOrdersOn (I := Entry) order
    (fun (i : Entry) (v : Parameter×Spatial) => prog.gaussianProduct names basis coords i (repack v))
    (fun _ => U) (fun _ => opened) entrySmooth A K compactA compactK (fun _ => contained)
  have second := Continuation.compactSmoothParameterFiniteOrdersOn (I := Unit) order
    (fun _ (v : Parameter×Spatial) => P.continuedGaussianTarget b q a ha imm names basis coords
      prog.u prog.right prog.left (repack v))
    (fun _ => U) (fun _ => opened) (fun _ => targetSmooth) A K compactA compactK (fun _ => contained)
  have hp := first.choose_spec.2
  have ht := second.choose_spec.2
  refine ⟨max first.choose second.choose,first.choose_spec.1.trans_le (le_max_left _ _),?_,?_⟩
  · exact fun i k hk p hpA x hx => (hp i k hk p hpA x hx).trans (le_max_left _ _)
  · exact fun k hk p hpA x hx => (ht () k hk p hpA x hx).trans (le_max_right _ _)

#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_pullback_jets
#print axioms MaterialKernelPatch.RawSignedProgram.compact_gaussian_fixed_parameter_jets

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
