import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData
import CriticalEmbedding.Coefficients.NativeMovingSignedAtlas

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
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
open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur MaterialKernelPatch.openedReadTables originalOpeningRiesz
  cubicKernelCoordinatesEquiv OriginalOpeningReserve
attribute [local irreducible] materialCompression originalIntegerHeld
  retainedPlaneExponent originalSquare materialSpray materialCubicForm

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
local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

section Program
set_option maxHeartbeats 250000

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ t,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f t)}
  {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)} {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker}
  {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}

local notation "C₀" => AtCompression q a ha imm
local notation "Z" => Zraw C₀
local notation:max "mark₀" w:arg => MarkAt (w).1.1 (w).1.2
local notation:max "W_at" w:arg => Forms b P (mark₀ w)
local notation:max "C_at" w:arg h:arg => AtCompression (w).1.1 (w).1.2 h imm
variable {b P}
local notation "Tang" => (plane⊓pivot.read.ker : Submodule ℝ Cov)

theorem bisect3_retype_buy
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign) (plane := plane) (pivot := pivot) F)
    (w : Z) (hx : w.1∈P.rawSource) (j : G)
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (x : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (test : ↥Tang → Prop → Prop)
    (paid : L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test) :
    L.ordinaryReserveWhere w hx j names (normal w.1.2) (basis w.1.2) test := by
  obtain ⟨ψ,r,l,d₂,dir,cent,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy⟩ := paid
  have buy' : ∀ α : ℝ, 0 < α →
      OriginalOpeningReserve
        (fun y => (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2) (L.u j w + (ψ y : Cov)) (r y) (l y)).1)
        (fun y => (P.openedReadTables b w.1.1 w.1.2 hx imm names (normal w.1.2) (basis w.1.2) (L.u j w + (ψ y : Cov)) (r y) (l y)).2)
        ![Pi.single 0 (1 : ℝ), d₂]
        (fun y => test (ψ y)
          (L.u j w + (ψ y : Cov) ∈ plane ∧ pivot.read (L.u j w + (ψ y : Cov)) = 1 ∧
            0 < sign * originalSquare (I := IM) (sprayMark ord (μ w.1.2)).1
              (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx) (L.u j w + (ψ y : Cov)))
              (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm (P.varyingStressEquiv b q a ha w.1.1 w.1.2 hx imm ((cubicKernelCoordinatesEquiv (C₀).ker).symm w.2))).val ∧
            finrank ℝ ((rightAt (W_at w) (C_at w hx) (L.u j w + (ψ y : Cov))).map
              (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx)).toLinearMap) = 2 ∧
            (∀ i, P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx) (r y i) ∈
              (rightAt (W_at w) (C_at w hx) (L.u j w + (ψ y : Cov))).map
                (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx)).toLinearMap) ∧
            (∀ η, η ∈ (rightAt (W_at w) (C_at w hx) (L.u j w + (ψ y : Cov))).map
                (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx)).toLinearMap ↔
              ∀ Q : chartStressKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f) radius B
                (materialRawDecode (n := n) w.1.1) (sprayMark ord (μ w.1.2)),
                packetPolarRow (n := n) (M := M) (sprayMark ord (μ w.1.2)).1
                  (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx) (L.u j w + (ψ y : Cov))) η Q.val = 0) ∧
            (∀ i η, packetPolarRow (n := n) (M := M) (sprayMark ord (μ w.1.2)).1
              (P.cotangentReindex (mark₀ w) (P.within_support (materialRawDecode (n := n) w.1.1, w.1.2) hx) (L.u j w + (ψ y : Cov))) η
              (P.intrinsicStressAtMark b w.1.1 w.1.2 hx imm ((originalOpeningRiesz (W_at w) (C_at w hx)).symm (l y i))).val = 0) ∧
            Surjective (intrinsicTerminalSchur (W_at w) Tang (C_at w hx) (L.u j w + (ψ y : Cov)))))
        (min α radius) := buy
  exact ⟨ψ,r,l,d₂,dir,cent,a₀,c₀,c₁,radius,gain,ind,pr,pg,low,rows,buy'⟩

end Program
end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
